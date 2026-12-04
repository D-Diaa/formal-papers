/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.FiniteRange
public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Block-Diagonal Stratification of Bounded Hilbert Space Operators

Given a complex Hilbert space `H` with a countable orthonormal basis `b : HilbertBasis ℕ ℂ H` and a
growth function `g : ℕ → ℕ`, the iterates `(g^[k]) 0` slice the basis indices into finite blocks
`[(g^[k]) 0, (g^[k + 1]) 0)`. Under standard Lean axioms, this module constructs the corresponding
finite-rank orthogonal projections, the unital `*`-subalgebra of block-diagonal operators, the
strong-operator-topology central block multiplier, and the compact tridiagonal stratification of
any bounded linear operator into two block-diagonal operators of norm at most `2 * ‖a‖` plus a
compact remainder of norm less than `δ / 2`.

## Main definitions

* `PaperLib.CStarAlgebra.hilbertBlockSubmodule`: the finite-dimensional block subspace
  `Submodule.span ℂ (b '' Set.Ico ((g^[k]) 0) ((g^[k + 1]) 0))`.
* `PaperLib.CStarAlgebra.hilbertBlockProj`: the orthogonal projection onto
  `hilbertBlockSubmodule b g k`.
* `PaperLib.CStarAlgebra.blockDiagonalSubalgebra`: the unital `*`-subalgebra of bounded operators
  commuting with all block projections `hilbertBlockProj b g k`.
* `PaperLib.CStarAlgebra.hilbertBlockMultiplier`: the strong-operator sum
  `∑_k c k • hilbertBlockProj b g k` for `c : ℕ →ᵇ ℂ` (totalized to `0` when `g` is not monotone).

## Main results

* `PaperLib.CStarAlgebra.hasSum_hilbertBlockProj`: strong-operator convergence of the block
  projections to the identity when `StrictMono g` and `0 < g 0`.
* `PaperLib.CStarAlgebra.mem_blockDiagonalSubalgebra_iff_hasSum`: characterization of membership
  in `blockDiagonalSubalgebra b g` by strong-operator block-diagonal summability.
* `PaperLib.CStarAlgebra.commute_hilbertBlockMultiplier`: every block multiplier lies in the
  center of `blockDiagonalSubalgebra b g`.
* `PaperLib.CStarAlgebra.exists_blockDiagonal_stratification_compact`: decomposition
  `a = a₀ + a₁ + K` with `a₀ ∈ blockDiagonalSubalgebra b g₀`, `a₁ ∈ blockDiagonalSubalgebra b g₁`,
  `K` compact, `‖a₀‖ ≤ 2 * ‖a‖`, `‖a₁‖ ≤ 2 * ‖a‖`, and `‖K‖ < δ / 2`.
* `PaperLib.CStarAlgebra.dense_span_iUnion_blockDiagonalSubalgebra` and
  `PaperLib.CStarAlgebra.topologicalClosure_span_iUnion_blockDiagonalSubalgebra`: norm density of
  the linear span of the union of `blockDiagonalSubalgebra b g` over strictly monotone `g` with
  `0 < g 0`.

## References

* J. W. Calkin, *Two-Sided Ideals and Congruences in the Ring of Bounded Operators in Hilbert
  Space*, Ann. of Math. **42** (1941), no. 4, 839--873, `doi:10.2307/1968771`.
* W. Arveson, *Notes on extensions of C*-algebras*, Duke Math. J. **44** (1977), no. 2,
  329--355, `doi:10.1215/s0012-7094-77-04414-3`.
* K. R. Davidson, *C*-Algebras by Example*, Fields Institute Monographs **6**, American
  Mathematical Society, 1996, `doi:10.1090/fim/006`.
* J. B. Conway, *A Course in Operator Theory*, Graduate Studies in Mathematics **21**, American
  Mathematical Society, 1999, `doi:10.1090/gsm/021`.
-/

public section

open Filter Set Submodule Topology
open scoped BoundedContinuousFunction InnerProductSpace

namespace PaperLib.CStarAlgebra

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### Finite-dimensional Hilbert basis block subspaces and projections -/

/-- The finite-dimensional subspace of `H` spanned by `b i` for
`i ∈ [(g^[k]) 0, (g^[k + 1]) 0)`. -/
@[expose] noncomputable def hilbertBlockSubmodule (b : HilbertBasis ℕ ℂ H) (g : ℕ → ℕ) (k : ℕ) :
    Submodule ℂ H :=
  Submodule.span ℂ (b '' Set.Ico ((g^[k]) 0) ((g^[k + 1]) 0))

/-- Explicit definition of `hilbertBlockSubmodule`. -/
theorem hilbertBlockSubmodule_def (b : HilbertBasis ℕ ℂ H) (g : ℕ → ℕ) (k : ℕ) :
    hilbertBlockSubmodule b g k = Submodule.span ℂ (b '' Set.Ico ((g^[k]) 0) ((g^[k + 1]) 0)) :=
  rfl

private lemma span_finset_Ico_basis_eq {b : HilbertBasis ℕ ℂ H} {l r : ℕ} :
    Submodule.span ℂ (Set.range fun i : Finset.Ico l r ↦ b i.1) =
      Submodule.span ℂ (b '' Set.Ico l r) := by
  congr 1; ext y; simp [Finset.mem_Ico, Set.mem_Ico]

private lemma norm_mul_mul_le_of_norm_le_one {P Q a : H →L[ℂ] H}
    (hP : ‖P‖ ≤ 1) (hQ : ‖Q‖ ≤ 1) : ‖P * a * Q‖ ≤ ‖a‖ :=
  calc ‖P * a * Q‖
      ≤ ‖P * a‖ * ‖Q‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (‖P‖ * ‖a‖) * 1 := mul_le_mul (ContinuousLinearMap.opNorm_comp_le _ _) hQ
        (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ (1 * ‖a‖) * 1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hP (norm_nonneg a)) zero_le_one
    _ = ‖a‖ := by ring

end

section BlockDiagonalStratification

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Each Hilbert basis block subspace is finite-dimensional. -/
instance instFiniteDimensionalHilbertBlockSubmodule (b : HilbertBasis ℕ ℂ H) (g : ℕ → ℕ)
    (k : ℕ) : FiniteDimensional ℂ (hilbertBlockSubmodule b g k) :=
  FiniteDimensional.span_of_finite ℂ ((Set.finite_Ico _ _).image b)

/-- Each Hilbert basis block subspace admits an orthogonal projection. -/
instance instHasOrthogonalProjectionHilbertBlockSubmodule (b : HilbertBasis ℕ ℂ H) (g : ℕ → ℕ)
    (k : ℕ) : (hilbertBlockSubmodule b g k).HasOrthogonalProjection := by
  have : CompleteSpace (hilbertBlockSubmodule b g k) :=
    (hilbertBlockSubmodule b g k).isClosed_of_finiteDimensional.completeSpace_coe
  infer_instance

/-- Orthogonal projection onto the `k`-th Hilbert basis block `hilbertBlockSubmodule b g k`. -/
@[expose] noncomputable def hilbertBlockProj (b : HilbertBasis ℕ ℂ H) (g : ℕ → ℕ) (k : ℕ) :
    H →L[ℂ] H :=
  (hilbertBlockSubmodule b g k).starProjection

/-- Explicit definition of `hilbertBlockProj`. -/
theorem hilbertBlockProj_def (b : HilbertBasis ℕ ℂ H) (g : ℕ → ℕ) (k : ℕ) :
    hilbertBlockProj b g k = (hilbertBlockSubmodule b g k).starProjection :=
  rfl

/-- Explicit expansion of `hilbertBlockProj b g k x` in the Hilbert basis `b`. -/
theorem hilbertBlockProj_apply (b : HilbertBasis ℕ ℂ H) (g : ℕ → ℕ) (k : ℕ) (x : H) :
    hilbertBlockProj b g k x =
      ∑ i ∈ Finset.Ico ((g^[k]) 0) ((g^[k + 1]) 0), ⟪b i, x⟫_ℂ • b i := by
  let s : Finset ℕ := Finset.Ico ((g^[k]) 0) ((g^[k + 1]) 0)
  have hv : Orthonormal ℂ (fun i : s ↦ b i.1) :=
    b.orthonormal.comp Subtype.val Subtype.val_injective
  have hU : Submodule.span ℂ (Set.range fun i : s ↦ b i.1) = hilbertBlockSubmodule b g k :=
    span_finset_Ico_basis_eq
  rw [hilbertBlockProj_def, hv.starProjection_apply_eq_sum hU x]
  exact Finset.sum_coe_sort s (fun i ↦ ⟪b i, x⟫_ℂ • b i)

/-- Every Hilbert block projection is self-adjoint. -/
theorem isSelfAdjoint_hilbertBlockProj (b : HilbertBasis ℕ ℂ H) (g : ℕ → ℕ) (k : ℕ) :
    IsSelfAdjoint (hilbertBlockProj b g k) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun u v ↦
    (hilbertBlockSubmodule b g k).inner_starProjection_left_eq_right u v

/-- The adjoint of `hilbertBlockProj b g k` is itself. -/
@[simp]
theorem star_hilbertBlockProj (b : HilbertBasis ℕ ℂ H) (g : ℕ → ℕ) (k : ℕ) :
    star (hilbertBlockProj b g k) = hilbertBlockProj b g k :=
  (isSelfAdjoint_hilbertBlockProj b g k).star_eq

/-- Every Hilbert block projection is idempotent. -/
@[simp]
theorem hilbertBlockProj_mul_self (b : HilbertBasis ℕ ℂ H) (g : ℕ → ℕ) (k : ℕ) :
    hilbertBlockProj b g k * hilbertBlockProj b g k = hilbertBlockProj b g k := by
  ext x; exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ x)

/-- Every Hilbert block projection has operator norm at most `1`. -/
theorem norm_hilbertBlockProj_le (b : HilbertBasis ℕ ℂ H) (g : ℕ → ℕ) (k : ℕ) :
    ‖hilbertBlockProj b g k‖ ≤ 1 :=
  Submodule.starProjection_norm_le _

/-- Every Hilbert block projection has finite-dimensional range. -/
theorem hasFiniteRange_hilbertBlockProj (b : HilbertBasis ℕ ℂ H) (g : ℕ → ℕ) (k : ℕ) :
    (hilbertBlockProj b g k : H →ₗ[ℂ] H).HasFiniteRange := by
  have hle : LinearMap.range (hilbertBlockProj b g k : H →ₗ[ℂ] H) ≤ hilbertBlockSubmodule b g k :=
    by rintro y ⟨x, rfl⟩; exact Submodule.starProjection_apply_mem _ x
  exact (Submodule.fg_iff_finiteDimensional _).mpr (Submodule.finiteDimensional_of_le hle)

private lemma monotone_iterate_zero {g : ℕ → ℕ} (hg : Monotone g) :
    Monotone fun k : ℕ ↦ (g^[k]) 0 := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  induction k with
  | zero => exact Nat.zero_le (g 0)
  | succ m ih => simpa only [Function.iterate_succ_apply'] using hg ih

private lemma strictMono_iterate_zero {g : ℕ → ℕ} (hg : StrictMono g) (hg0 : 0 < g 0) :
    StrictMono fun k : ℕ ↦ (g^[k]) 0 := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  induction k with
  | zero => simpa using hg0
  | succ m ih => simpa only [Function.iterate_succ_apply'] using hg ih

private lemma hilbertBlockProj_basis (b : HilbertBasis ℕ ℂ H) (g : ℕ → ℕ) (k j : ℕ) :
    hilbertBlockProj b g k (b j) =
      if j ∈ Finset.Ico ((g^[k]) 0) ((g^[k + 1]) 0) then b j else 0 := by
  rw [hilbertBlockProj_apply]
  have horth := (orthonormal_iff_ite (𝕜 := ℂ)).mp b.orthonormal
  by_cases hj : j ∈ Finset.Ico ((g^[k]) 0) ((g^[k + 1]) 0)
  · simp only [hj, ite_true]
    rw [Finset.sum_eq_single j]
    · rw [horth j j]; simp only [ite_true, one_smul]
    · intro i _ hij; rw [horth i j, ite_eq_right (fun h ↦ absurd h hij), zero_smul]
    · intro hnot; exact absurd hj hnot
  · simp only [hj, ite_false]; refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
    rw [horth i j, ite_eq_right (fun h ↦ absurd h hij), zero_smul]

/-- When `g` is monotone, distinct Hilbert block projections are mutually orthogonal. -/
theorem hilbertBlockProj_mul_of_ne (b : HilbertBasis ℕ ℂ H) {g : ℕ → ℕ} (hg : Monotone g)
    {j k : ℕ} (hjk : j ≠ k) :
    hilbertBlockProj b g j * hilbertBlockProj b g k = 0 := by
  have hd : Monotone fun m : ℕ ↦ (g^[m]) 0 := monotone_iterate_zero hg
  ext x; rw [mul_apply_eq_comp, zero_apply]
  rw [hilbertBlockProj_apply b g k x, map_sum]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [map_smul, hilbertBlockProj_basis, ite_eq_right, smul_zero]
  rw [Finset.mem_Ico] at hi ⊢; intro hji
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · exact absurd (lt_of_lt_of_le hji.2 (le_trans (hd (Nat.succ_le_of_lt hlt)) hi.1)) (lt_irrefl _)
  · exact absurd (lt_of_lt_of_le hi.2 (le_trans (hd (Nat.succ_le_of_lt hgt)) hji.1)) (lt_irrefl _)

private lemma biUnion_range_Ico {d : ℕ → ℕ} (hd0 : d 0 = 0) (hd : Monotone d) (M : ℕ) :
    (Finset.range M).biUnion (fun k ↦ Finset.Ico (d k) (d (k + 1))) = Finset.Ico 0 (d M) := by
  induction M with
  | zero => simp [hd0]
  | succ m ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, ih, Finset.union_comm]
    ext i; simp only [Finset.mem_union, Finset.mem_Ico]
    have hmm : d m ≤ d (m + 1) := hd (Nat.le_succ m)
    omega

/-- When `g` is strictly monotone and `0 < g 0`, the Hilbert block projections sum unconditionally
to the identity in the strong operator topology. -/
theorem hasSum_hilbertBlockProj (b : HilbertBasis ℕ ℂ H) {g : ℕ → ℕ} (hg : StrictMono g)
    (hg0 : 0 < g 0) (x : H) :
    HasSum (fun k : ℕ ↦ hilbertBlockProj b g k x) x := by
  let d : ℕ → ℕ := fun k ↦ (g^[k]) 0
  have hd : StrictMono d := strictMono_iterate_zero hg hg0
  have hrepr : HasSum (fun i : ℕ ↦ ⟪b i, x⟫_ℂ • b i) x := by
    simpa only [b.repr_apply_apply] using b.hasSum_repr x
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ℕ ↦ Finset.Ico (d k) (d (k + 1))) := by
    intro j k hjk; rw [Function.onFun, Finset.disjoint_left]; intro i hj hk
    rw [Finset.mem_Ico] at hj hk
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have hle := hd.monotone (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_eq_add_one] at hle; omega
    · have hle := hd.monotone (Nat.succ_le_of_lt hgt)
      rw [Nat.succ_eq_add_one] at hle; omega
  refine HasSum.hasSum_of_sum_eq (g := fun i : ℕ ↦ ⟪b i, x⟫_ℂ • b i) (fun u ↦ ?_) hrepr
  have hex : ∃ M : ℕ, u ⊆ Finset.Ico 0 (d M) := by
    by_cases hu : u.Nonempty
    · refine ⟨u.max' hu + 1, fun i hi ↦ Finset.mem_Ico.mpr ⟨Nat.zero_le _, ?_⟩⟩
      exact lt_of_le_of_lt (u.le_max' i hi) (hd.id_le _)
    · rw [Finset.not_nonempty_iff_eq_empty] at hu; subst hu; exact ⟨0, Finset.empty_subset _⟩
  rcases hex with ⟨M, huM⟩
  refine ⟨Finset.range M, fun v' hv' ↦ ?_⟩
  refine ⟨v'.biUnion (fun k ↦ Finset.Ico (d k) (d (k + 1))), ?_, ?_⟩
  · refine huM.trans ?_; rw [← biUnion_range_Ico rfl hd.monotone M]
    exact Finset.biUnion_subset_biUnion_of_subset_left _ hv'
  · rw [Finset.sum_biUnion (fun j _ k _ hjk ↦ hdisj hjk)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact (hilbertBlockProj_apply b g k x).symm

/-! ### Strong-operator summation of orthogonally supported bounded blocks -/

private lemma exists_sotBlockSum {E : ℕ → H →L[ℂ] H}
    (hE_sa : ∀ m, IsSelfAdjoint (E m)) (hE_idem : ∀ m, E m * E m = E m)
    (hE_orth : Pairwise fun m n ↦ E m * E n = 0)
    {T : ℕ → H →L[ℂ] H} {C : ℝ} (hC : 0 ≤ C)
    (hT_left : ∀ m, E m * T m = T m) (hT_right : ∀ m, T m * E m = T m)
    (hT_norm : ∀ m, ‖T m‖ ≤ C) :
    ∃ S : H →L[ℂ] H,
      (∀ x : H, HasSum (fun m : ℕ ↦ T m x) (S x)) ∧
      ‖S‖ ≤ C ∧
      ∀ m : ℕ, E m * S = T m ∧ S * E m = T m := by
  -- Step 1: Orthogonality of block-supported images and Bessel inequality for `E`.
  have horth_vec : ∀ (F : ℕ → H →L[ℂ] H), (∀ m, E m * F m = F m) →
      ∀ x : H, Pairwise fun m n ↦ ⟪F m x, F n x⟫_ℂ = 0 := by
    intro F hF x m n hmn
    have hm : F m x = E m (F m x) := by rw [← mul_apply_eq_comp, hF m]
    have hn : F n x = E n (F n x) := by rw [← mul_apply_eq_comp, hF n]
    rw [hm, hn, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      (hE_sa m).star_eq, ← mul_apply_eq_comp, hE_orth hmn, zero_apply, inner_zero_right]
  have hsum_E_le : ∀ (x : H) (s : Finset ℕ), ∑ m ∈ s, ‖E m x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    intro x s
    let Ps : H →L[ℂ] H := ∑ m ∈ s, E m
    have hPs_sa : IsSelfAdjoint Ps := by
      change star (∑ m ∈ s, E m) = ∑ m ∈ s, E m
      rw [star_sum]; exact Finset.sum_congr rfl fun m _ ↦ (hE_sa m).star_eq
    have hPs_idem : Ps * Ps = Ps := by
      dsimp only [Ps]; rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.sum_eq_single m (fun n _ hnm ↦ hE_orth hnm.symm) (fun h ↦ absurd hm h), hE_idem m]
    have hPs_norm : ‖Ps x‖ ≤ ‖x‖ := by
      rcases eq_or_lt_of_le (norm_nonneg (Ps x)) with h0 | hpos
      · linarith [norm_nonneg x]
      · have hsq : ‖Ps x‖ ^ 2 ≤ ‖x‖ * ‖Ps x‖ := by
          have heq : ⟪Ps x, Ps x⟫_ℂ = ⟪x, Ps x⟫_ℂ := by
            calc ⟪Ps x, Ps x⟫_ℂ
                = ⟪x, (ContinuousLinearMap.adjoint Ps) (Ps x)⟫_ℂ :=
                  (ContinuousLinearMap.adjoint_inner_right Ps x (Ps x)).symm
              _ = ⟪x, (Ps * Ps) x⟫_ℂ := by
                  rw [← ContinuousLinearMap.star_eq_adjoint, hPs_sa.star_eq, mul_apply_eq_comp]
              _ = ⟪x, Ps x⟫_ℂ := by rw [hPs_idem]
          have hre : ‖Ps x‖ ^ 2 = (⟪x, Ps x⟫_ℂ).re :=
            (inner_self_eq_norm_sq (Ps x)).symm.trans (congrArg RCLike.re heq)
          exact hre.le.trans ((Complex.re_le_norm _).trans (norm_inner_le_norm x (Ps x)))
        exact le_of_mul_le_mul_right (by simpa [sq] using hsq) hpos
    have hpyth := TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero
      ((horth_vec E hE_idem x).set_pairwise ↑s)
    rw [← hpyth, ← sum_apply s E x]
    exact pow_le_pow_left₀ (norm_nonneg _) hPs_norm 2
  -- Step 2: Pointwise unconditional convergence and norm bound `‖S x‖ ≤ C * ‖x‖`.
  have hconv : ∀ x : H, ∃ y : H, HasSum (fun m : ℕ ↦ T m x) y ∧ ‖y‖ ≤ C * ‖x‖ := by
    intro x
    have hsummCE : Summable fun m : ℕ ↦ C ^ 2 * ‖E m x‖ ^ 2 :=
      (summable_of_sum_le (fun _ ↦ sq_nonneg _) (hsum_E_le x)).mul_left (C ^ 2)
    have hT_sq : ∀ t : Finset ℕ, ‖∑ m ∈ t, T m x‖ ^ 2 ≤ ∑ m ∈ t, C ^ 2 * ‖E m x‖ ^ 2 := by
      intro t
      rw [TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero
        ((horth_vec T hT_left x).set_pairwise ↑t)]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      have h1 : ‖T m x‖ ≤ C * ‖E m x‖ := by
        conv_lhs => rw [← hT_right m, mul_apply_eq_comp]
        exact ((T m).le_opNorm (E m x)).trans
          (mul_le_mul_of_nonneg_right (hT_norm m) (norm_nonneg _))
      linarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, mul_pow C ‖E m x‖ 2]
    have hcauchy : CauchySeq (fun s : Finset ℕ ↦ ∑ m ∈ s, T m x) := by
      rw [cauchySeq_finset_iff_vanishing_norm]; intro ε hε
      obtain ⟨s₀, hs₀⟩ := cauchySeq_finset_iff_vanishing_norm.mp hsummCE.hasSum.cauchySeq
        (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨s₀, fun t hts₀ ↦ ?_⟩; have hlt := hs₀ t hts₀
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)] at hlt
      exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ((hT_sq t).trans_lt hlt)
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨y, hy, le_of_tendsto' hy.norm fun s ↦ ?_⟩
    have hbd : ‖∑ m ∈ s, T m x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
      calc ‖∑ m ∈ s, T m x‖ ^ 2 ≤ ∑ m ∈ s, C ^ 2 * ‖E m x‖ ^ 2 := hT_sq s
        _ = C ^ 2 * ∑ m ∈ s, ‖E m x‖ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ C ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left (hsum_E_le x s) (sq_nonneg C)
        _ = (C * ‖x‖) ^ 2 := (mul_pow C ‖x‖ 2).symm
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg x))).mp hbd
  -- Step 3: Assemble the bounded linear operator `S` and verify block extraction `E m * S = T m`.
  choose sFun hs_sum hs_norm using hconv
  let SLin : H →ₗ[ℂ] H :=
    { toFun := sFun
      map_add' := fun x y ↦ ((hs_sum x).add (hs_sum y)).unique
        (by simpa only [map_add] using hs_sum (x + y)) |> Eq.symm
      map_smul' := fun α x ↦ ((hs_sum x).const_smul α).unique
        (by simpa only [map_smul] using hs_sum (α • x)) |> Eq.symm }
  let S : H →L[ℂ] H := SLin.mkContinuous C hs_norm
  have hS_sum : ∀ x : H, HasSum (fun m : ℕ ↦ T m x) (S x) := hs_sum
  refine ⟨S, hS_sum, SLin.mkContinuous_norm_le hC hs_norm, fun m₀ ↦ ⟨?_, ?_⟩⟩
  · ext x
    have hmap : HasSum (fun m : ℕ ↦ E m₀ (T m x)) (E m₀ (S x)) := (hS_sum x).mapL (E m₀)
    refine (hmap.congr_fun fun m ↦ ?_).unique (hasSum_ite_eq m₀ (T m₀ x))
    by_cases hm : m = m₀
    · subst hm; simp only [ite_true]; rw [← mul_apply_eq_comp, hT_left m]
    · rw [ite_eq_right (fun h ↦ absurd h hm), ← hT_left m, mul_apply_eq_comp,
        ← mul_apply_eq_comp, hE_orth (Ne.symm hm), zero_apply]
  · ext x
    refine ((hS_sum (E m₀ x)).congr_fun fun m ↦ ?_).unique (hasSum_ite_eq m₀ (T m₀ x))
    by_cases hm : m = m₀
    · subst hm; simp only [ite_true]; rw [← mul_apply_eq_comp, hT_right m]
    · rw [ite_eq_right (fun h ↦ absurd h hm), ← hT_right m, mul_apply_eq_comp,
        ← mul_apply_eq_comp, ← mul_apply_eq_comp, mul_assoc, hE_orth hm, mul_zero, zero_apply]

/-! ### Block-diagonal `*`-subalgebra and central block multiplier -/

/-- The unital `*`-subalgebra of `H →L[ℂ] H` consisting of operators commuting with every Hilbert
block projection `hilbertBlockProj b g k`. -/
noncomputable def blockDiagonalSubalgebra (b : HilbertBasis ℕ ℂ H) (g : ℕ → ℕ) :
    StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := {x : H →L[ℂ] H | ∀ k : ℕ, hilbertBlockProj b g k * x = x * hilbertBlockProj b g k}
  mul_mem' {x y} hx hy k := by rw [← mul_assoc, hx k, mul_assoc, hy k, ← mul_assoc]
  one_mem' k := by rw [mul_one, one_mul]
  add_mem' {x y} hx hy k := by rw [mul_add, add_mul, hx k, hy k]
  zero_mem' k := by rw [mul_zero, zero_mul]
  algebraMap_mem' c k := (Algebra.commutes c (hilbertBlockProj b g k)).symm
  star_mem' {x} hx k := by
    have h := (congrArg star (hx k)).symm
    rwa [star_mul, star_mul, star_hilbertBlockProj] at h

/-- Membership in `blockDiagonalSubalgebra b g` is commutation with all `hilbertBlockProj b g k`. -/
theorem mem_blockDiagonalSubalgebra_iff {b : HilbertBasis ℕ ℂ H} {g : ℕ → ℕ} {x : H →L[ℂ] H} :
    x ∈ blockDiagonalSubalgebra b g ↔
      ∀ k : ℕ, hilbertBlockProj b g k * x = x * hilbertBlockProj b g k :=
  Iff.rfl

/-- When `g` is strictly monotone and `0 < g 0`, `x ∈ blockDiagonalSubalgebra b g` if and only if
`x` equals the strong-operator sum of its diagonal block compressions. -/
theorem mem_blockDiagonalSubalgebra_iff_hasSum {b : HilbertBasis ℕ ℂ H} {g : ℕ → ℕ}
    (hg : StrictMono g) (hg0 : 0 < g 0) {x : H →L[ℂ] H} :
    x ∈ blockDiagonalSubalgebra b g ↔
      ∀ v : H, HasSum (fun k : ℕ ↦ hilbertBlockProj b g k (x (hilbertBlockProj b g k v))) (x v) :=
  by
  constructor
  · intro hx v
    refine (hasSum_hilbertBlockProj b hg hg0 (x v)).congr_fun fun k ↦ ?_
    have hk : x (hilbertBlockProj b g k v) = hilbertBlockProj b g k (x v) :=
      congrArg (fun L : H →L[ℂ] H ↦ L v) (hx k).symm
    rw [hk, ← mul_apply_eq_comp, hilbertBlockProj_mul_self]
  · intro hsum j
    ext v; simp only [mul_apply_eq_comp]
    have hleft := (hsum v).mapL (hilbertBlockProj b g j)
    have hright := hsum (hilbertBlockProj b g j v)
    have hsingle := hasSum_ite_eq j (hilbertBlockProj b g j (x (hilbertBlockProj b g j v)))
    have hl_eq : hilbertBlockProj b g j (x v) =
        hilbertBlockProj b g j (x (hilbertBlockProj b g j v)) := by
      refine hleft.unique (hsingle.congr_fun fun k ↦ ?_)
      by_cases hkj : k = j
      · subst hkj; simp only [ite_true]; rw [← mul_apply_eq_comp, hilbertBlockProj_mul_self]
      · rw [ite_eq_right (fun h ↦ absurd h hkj), ← mul_apply_eq_comp,
          hilbertBlockProj_mul_of_ne b hg.monotone (Ne.symm hkj), zero_apply]
    have hr_eq : x (hilbertBlockProj b g j v) =
        hilbertBlockProj b g j (x (hilbertBlockProj b g j v)) := by
      refine hright.unique (hsingle.congr_fun fun k ↦ ?_)
      by_cases hkj : k = j
      · subst hkj; simp only [ite_true]
        rw [← mul_apply_eq_comp (hilbertBlockProj b g k) (hilbertBlockProj b g k),
          hilbertBlockProj_mul_self]
      · rw [ite_eq_right (fun h ↦ absurd h hkj)]
        have h0 : hilbertBlockProj b g k (x (hilbertBlockProj b g k (hilbertBlockProj b g j v))) =
            0 := by
          rw [← mul_apply_eq_comp (hilbertBlockProj b g k) (hilbertBlockProj b g j),
            hilbertBlockProj_mul_of_ne b hg.monotone hkj, zero_apply, map_zero, map_zero]
        exact h0
    exact hl_eq.trans hr_eq.symm

private lemma hilbertBlockMultiplier_aux (b : HilbertBasis ℕ ℂ H) {g : ℕ → ℕ} (hg : Monotone g)
    (c : ℕ →ᵇ ℂ) :
    ∃ S : H →L[ℂ] H,
      (∀ x : H, HasSum (fun k : ℕ ↦ c k • hilbertBlockProj b g k x) (S x)) ∧
      ‖S‖ ≤ ‖c‖ ∧
      ∀ k : ℕ, hilbertBlockProj b g k * S = c k • hilbertBlockProj b g k ∧
        S * hilbertBlockProj b g k = c k • hilbertBlockProj b g k := by
  refine exists_sotBlockSum (E := hilbertBlockProj b g)
    (isSelfAdjoint_hilbertBlockProj b g) (hilbertBlockProj_mul_self b g)
    (fun _ _ hjk ↦ hilbertBlockProj_mul_of_ne b hg hjk) (norm_nonneg c)
    (T := fun k ↦ c k • hilbertBlockProj b g k)
    (fun k ↦ by rw [mul_smul_comm, hilbertBlockProj_mul_self])
    (fun k ↦ by rw [smul_mul_assoc, hilbertBlockProj_mul_self])
    (fun k ↦ ?_)
  rw [norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_hilbertBlockProj_le b g k)).trans
    (BoundedContinuousFunction.norm_coe_le_norm c k)

/-- The strong-operator block multiplier `∑_k c k • hilbertBlockProj b g k` for `c : ℕ →ᵇ ℂ` when
`g` is monotone, and `0` otherwise. -/
noncomputable def hilbertBlockMultiplier (b : HilbertBasis ℕ ℂ H) (g : ℕ → ℕ) (c : ℕ →ᵇ ℂ) :
    H →L[ℂ] H := by
  classical exact if hg : Monotone g then
    Classical.choose (hilbertBlockMultiplier_aux b hg c) else 0

private lemma hilbertBlockMultiplier_eq_zero_of_not_monotone (b : HilbertBasis ℕ ℂ H) {g : ℕ → ℕ}
    (hg : ¬ Monotone g) (c : ℕ →ᵇ ℂ) : hilbertBlockMultiplier b g c = 0 := by
  classical dsimp only [hilbertBlockMultiplier]; simp [hg]

/-- When `g` is monotone, `hilbertBlockMultiplier b g c x` is the strong-operator sum of
`c k • hilbertBlockProj b g k x`. -/
theorem hasSum_hilbertBlockMultiplier (b : HilbertBasis ℕ ℂ H) {g : ℕ → ℕ} (hg : Monotone g)
    (c : ℕ →ᵇ ℂ) (x : H) :
    HasSum (fun k : ℕ ↦ c k • hilbertBlockProj b g k x) (hilbertBlockMultiplier b g c x) := by
  classical dsimp only [hilbertBlockMultiplier]; rw [dite_eq_left hg]
  exact (Classical.choose_spec (hilbertBlockMultiplier_aux b hg c)).1 x

/-- `hilbertBlockMultiplier b g c` has operator norm at most `‖c‖`. -/
theorem norm_hilbertBlockMultiplier_le (b : HilbertBasis ℕ ℂ H) (g : ℕ → ℕ) (c : ℕ →ᵇ ℂ) :
    ‖hilbertBlockMultiplier b g c‖ ≤ ‖c‖ := by
  classical dsimp only [hilbertBlockMultiplier]; split_ifs with hg
  · exact (Classical.choose_spec (hilbertBlockMultiplier_aux b hg c)).2.1
  · simp

/-- Multiplying `hilbertBlockMultiplier b g c` on the left by `hilbertBlockProj b g k` extracts the
`k`-th scalar multiple `c k • hilbertBlockProj b g k`. -/
theorem hilbertBlockProj_mul_hilbertBlockMultiplier (b : HilbertBasis ℕ ℂ H) {g : ℕ → ℕ}
    (hg : Monotone g) (c : ℕ →ᵇ ℂ) (k : ℕ) :
    hilbertBlockProj b g k * hilbertBlockMultiplier b g c = c k • hilbertBlockProj b g k := by
  classical dsimp only [hilbertBlockMultiplier]; rw [dite_eq_left hg]
  exact ((Classical.choose_spec (hilbertBlockMultiplier_aux b hg c)).2.2 k).1

/-- Every block multiplier belongs to `blockDiagonalSubalgebra b g`. -/
theorem hilbertBlockMultiplier_mem_blockDiagonalSubalgebra (b : HilbertBasis ℕ ℂ H) (g : ℕ → ℕ)
    (c : ℕ →ᵇ ℂ) : hilbertBlockMultiplier b g c ∈ blockDiagonalSubalgebra b g := by
  classical rw [mem_blockDiagonalSubalgebra_iff]; intro k
  dsimp only [hilbertBlockMultiplier]; split_ifs with hg
  · have hk := (Classical.choose_spec (hilbertBlockMultiplier_aux b hg c)).2.2 k
    exact hk.1.trans hk.2.symm
  · simp

/-- `hilbertBlockMultiplier b g c` commutes with every element of `blockDiagonalSubalgebra b g`. -/
theorem commute_hilbertBlockMultiplier (b : HilbertBasis ℕ ℂ H) (g : ℕ → ℕ) (c : ℕ →ᵇ ℂ)
    {x : H →L[ℂ] H} (hx : x ∈ blockDiagonalSubalgebra b g) :
    Commute (hilbertBlockMultiplier b g c) x := by
  classical change hilbertBlockMultiplier b g c * x = x * hilbertBlockMultiplier b g c
  by_cases hg : Monotone g
  · ext v; simp only [mul_apply_eq_comp]
    have h1 := hasSum_hilbertBlockMultiplier b hg c (x v)
    have h2 := (hasSum_hilbertBlockMultiplier b hg c v).mapL x
    refine h1.unique (h2.congr_fun fun k ↦ ?_)
    rw [map_smul]; congr 1
    exact congrArg (fun L : H →L[ℂ] H ↦ L v) (hx k)
  · rw [hilbertBlockMultiplier_eq_zero_of_not_monotone b hg c, zero_mul, mul_zero]

/-- `hilbertBlockMultiplier` commutes with the involution `star`. -/
@[simp]
theorem star_hilbertBlockMultiplier (b : HilbertBasis ℕ ℂ H) (g : ℕ → ℕ) (c : ℕ →ᵇ ℂ) :
    star (hilbertBlockMultiplier b g c) = hilbertBlockMultiplier b g (star c) := by
  classical by_cases hg : Monotone g
  · ext y
    refine ext_inner_left ℂ fun x ↦ ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    have hL : HasSum (fun k : ℕ ↦ ⟪c k • hilbertBlockProj b g k x, y⟫_ℂ)
        ⟪hilbertBlockMultiplier b g c x, y⟫_ℂ := by
      simpa only [ContinuousLinearMap.flip_apply, innerSL_apply_apply] using
        (hasSum_hilbertBlockMultiplier b hg c x).mapL ((innerSL ℂ).flip y)
    have hR : HasSum (fun k : ℕ ↦ ⟪x, (star c) k • hilbertBlockProj b g k y⟫_ℂ)
        ⟪x, hilbertBlockMultiplier b g (star c) y⟫_ℂ :=
      (hasSum_hilbertBlockMultiplier b hg (star c) y).mapL (innerSL ℂ x)
    refine hL.unique (hR.congr_fun fun k ↦ ?_)
    rw [inner_smul_right, inner_smul_left, BoundedContinuousFunction.star_apply, Complex.star_def,
      ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      star_hilbertBlockProj]
  · rw [hilbertBlockMultiplier_eq_zero_of_not_monotone b hg c,
      hilbertBlockMultiplier_eq_zero_of_not_monotone b hg (star c), star_zero]

/-! ### Piecewise-linear growth interpolation and compact tridiagonal stratification -/

private lemma exists_strictMono_iterate_eq {d : ℕ → ℕ} (hd0 : d 0 = 0) (hd1 : 0 < d 1)
    (hgap : ∀ k : ℕ, d (k + 1) - d k ≤ d (k + 2) - d (k + 1)) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ 0 < g 0 ∧ ∀ k : ℕ, (g^[k]) 0 = d k := by
  have hd_lt : ∀ k : ℕ, d k < d (k + 1) := fun k ↦ by
    induction k with
    | zero => simpa [hd0] using hd1
    | succ k ih =>
      have hgk := hgap k
      rw [show k + 1 + 1 = k + 2 from rfl]
      omega
  have hd_mono : StrictMono d := strictMono_nat_of_lt_succ hd_lt
  have hex_idx : ∀ m : ℕ, ∃ k : ℕ, d k ≤ m ∧ m < d (k + 1) := fun m ↦ by
    induction m with
    | zero => exact ⟨0, by omega, hd1⟩
    | succ m ih =>
      obtain ⟨k, hle, hlt⟩ := ih
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hlt) with hlt' | heq
      · exact ⟨k, Nat.le_succ_of_le hle, hlt'⟩
      · refine ⟨k + 1, ?_, ?_⟩
        · rw [Nat.succ_eq_add_one] at heq; omega
        · rw [Nat.succ_eq_add_one] at heq; rw [heq]; exact hd_lt (k + 1)
  have huniq : ∀ {m k₁ k₂ : ℕ}, d k₁ ≤ m → m < d (k₁ + 1) → d k₂ ≤ m → m < d (k₂ + 1) →
      k₁ = k₂ := by
    intro m k₁ k₂ h1a h1b h2a h2b
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · have hle := hd_mono.monotone (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_eq_add_one] at hle; omega
    · rfl
    · have hle := hd_mono.monotone (Nat.succ_le_of_lt hgt)
      rw [Nat.succ_eq_add_one] at hle; omega
  let idx : ℕ → ℕ := fun m ↦ Classical.choose (hex_idx m)
  have hidx : ∀ m : ℕ, d (idx m) ≤ m ∧ m < d (idx m + 1) := fun m ↦
    Classical.choose_spec (hex_idx m)
  have hidx_eq : ∀ {m k : ℕ}, d k ≤ m → m < d (k + 1) → idx m = k := fun h1 h2 ↦
    huniq (hidx _).1 (hidx _).2 h1 h2
  let g : ℕ → ℕ := fun m ↦ d (idx m + 1) + (m - d (idx m))
  have hg_d : ∀ k : ℕ, g (d k) = d (k + 1) := fun k ↦ by
    have hk : idx (d k) = k := hidx_eq le_rfl (hd_lt k)
    simp [g, hk]
  have hg_iter : ∀ k : ℕ, (g^[k]) 0 = d k := fun k ↦ by
    induction k with
    | zero => exact hd0.symm
    | succ k ih => rw [Function.iterate_succ_apply', ih, hg_d k]
  have hg_mono : StrictMono g := strictMono_nat_of_lt_succ fun m ↦ by
    set k := idx m
    obtain ⟨hle, hlt⟩ := hidx m
    have hg_eq : ∀ x, g x = d (idx x + 1) + (x - d (idx x)) := fun _ ↦ rfl
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hlt) with hlt' | heq
    · have hk1 : idx (m + 1) = k := hidx_eq (Nat.le_succ_of_le hle) hlt'
      have hle_k : d k ≤ m := hle
      rw [hg_eq m, hg_eq (m + 1), hk1, show idx m = k from rfl]; omega
    · rw [Nat.succ_eq_add_one] at heq
      have hlt_next : d (k + 1) < d (k + 2) := hd_lt (k + 1)
      have hk1 : idx (m + 1) = k + 1 :=
        hidx_eq (by rw [heq]) (by rw [heq]; exact hlt_next)
      have hg_gap : d (k + 1) - d k ≤ d (k + 2) - d (k + 1) := hgap k
      have hdk : d k < d (k + 1) := hd_lt k
      rw [hg_eq m, hg_eq (m + 1), hk1, show idx m = k from rfl,
        show k + 1 + 1 = k + 2 from rfl]
      omega
  exact ⟨g, hg_mono, by rw [show g 0 = g (d 0) by rw [hd0], hg_d 0]; exact hd1, hg_iter⟩

private lemma tendsto_finset_sum_seq {ι α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] (s : Finset ι) {f : ι → ℕ → α} {a : ι → α}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | @insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma prefixProj_tail_tendsto (b : HilbertBasis ℕ ℂ H) (B : H →L[ℂ] H) (r : ℕ) :
    Tendsto (fun M : ℕ ↦ ‖(1 - hilbertBlockProj b (fun _ ↦ M) 0) * B *
      hilbertBlockProj b (fun _ ↦ r) 0‖) atTop (𝓝 0) := by
  let Q : ℕ → H →L[ℂ] H := fun m ↦ hilbertBlockProj b (fun _ ↦ m) 0
  have hQ_tendsto : ∀ y : H, Tendsto (fun M : ℕ ↦ ‖(1 - Q M) y‖) atTop (𝓝 0) := fun y ↦ by
    have hsum : Tendsto (fun M : ℕ ↦ Q M y) atTop (𝓝 y) := by
      refine ((b.hasSum_repr y).tendsto_sum_nat).congr fun M ↦ ?_
      rw [hilbertBlockProj_apply]
      change ∑ i ∈ Finset.range M, b.repr y i • b i =
        ∑ i ∈ Finset.Ico ((fun _ ↦ M)^[0] 0) ((fun _ ↦ M)^[0 + 1] 0), ⟪b i, y⟫_ℂ • b i
      simp only [b.repr_apply_apply]
      rw [Function.iterate_zero_apply, Nat.zero_add, Function.iterate_one, Nat.Ico_zero_eq_range]
    have hsub : Tendsto (fun M : ℕ ↦ y - Q M y) atTop (𝓝 (y - y)) :=
      tendsto_const_nhds.sub hsum
    have hnorm := hsub.norm
    rw [sub_self, norm_zero] at hnorm
    exact hnorm.congr fun M ↦ by simp only [sub_apply, one_apply_eq_self]
  have hsum0 : Tendsto (fun M : ℕ ↦ ∑ i ∈ Finset.range r, ‖(1 - Q M) (B (b i))‖) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum_seq (Finset.range r) fun i _ ↦ hQ_tendsto (B (b i))
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun M ↦ ?_) hsum0
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun x ↦ ?_
  have hQr : Q r x = ∑ i ∈ Finset.range r, ⟪b i, x⟫_ℂ • b i := by
    rw [hilbertBlockProj_apply]
    change ∑ i ∈ Finset.Ico ((fun _ ↦ r)^[0] 0) ((fun _ ↦ r)^[0 + 1] 0), ⟪b i, x⟫_ℂ • b i = _
    rw [Function.iterate_zero_apply, Nat.zero_add, Function.iterate_one, Nat.Ico_zero_eq_range]
  calc ‖((1 - Q M) * B * Q r) x‖
      = ‖∑ i ∈ Finset.range r, ⟪b i, x⟫_ℂ • (1 - Q M) (B (b i))‖ := by
        simp only [mul_apply_eq_comp, hQr, map_sum, map_smul]
    _ ≤ ∑ i ∈ Finset.range r, ‖⟪b i, x⟫_ℂ • (1 - Q M) (B (b i))‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range r, ‖(1 - Q M) (B (b i))‖ * ‖x‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_smul, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact (norm_inner_le_norm (b i) x).trans (by rw [b.orthonormal.1 i, one_mul])
    _ = (∑ i ∈ Finset.range r, ‖(1 - Q M) (B (b i))‖) * ‖x‖ := (Finset.sum_mul _ _ _).symm

private lemma hilbertBlockProj_eq_sub_prefixProj (b : HilbertBasis ℕ ℂ H) {g : ℕ → ℕ}
    (hg : Monotone g) (k : ℕ) :
    hilbertBlockProj b g k =
      hilbertBlockProj b (fun _ ↦ (g^[k + 1]) 0) 0 -
        hilbertBlockProj b (fun _ ↦ (g^[k]) 0) 0 := by
  have hle : (g^[k]) 0 ≤ (g^[k + 1]) 0 := monotone_iterate_zero hg (Nat.le_succ k)
  ext x; simp only [sub_apply, hilbertBlockProj_apply]
  have hunion : Finset.Ico 0 ((g^[k]) 0) ∪ Finset.Ico ((g^[k]) 0) ((g^[k + 1]) 0) =
      Finset.Ico 0 ((g^[k + 1]) 0) := by
    ext i; simp only [Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.Ico 0 ((g^[k]) 0)) (Finset.Ico ((g^[k]) 0) ((g^[k + 1]) 0)) := by
    rw [Finset.disjoint_left]; intro i h1 h2; rw [Finset.mem_Ico] at h1 h2; omega
  have hsum := Finset.sum_union hdisj (f := fun i ↦ ⟪b i, x⟫_ℂ • b i)
  rw [hunion] at hsum
  have h0 : ∀ m : ℕ, ((fun _ ↦ m)^[0]) 0 = 0 := fun _ ↦ rfl
  have h1 : ∀ m : ℕ, ((fun _ ↦ m)^[0 + 1]) 0 = m := fun _ ↦ rfl
  rw [h0, h1, h0, h1, hsum, add_sub_cancel_left]

private lemma exists_blockDiagonal_remainder_aux
    (b : HilbertBasis ℕ ℂ H) (a : H →L[ℂ] H) {δ : ℝ} (hδ : 0 < δ)
    (Q : ℕ → H →L[ℂ] H) (hQ0 : Q 0 = 0)
    (n : ℕ → ℕ) (hn0 : n 0 = 0)
    (hn_tail1 : ∀ k : ℕ, ‖(1 - Q (n (k + 2))) * a * Q (n (k + 1))‖ < δ / 2 ^ (k + 6))
    (hn_tail2 : ∀ k : ℕ, ‖Q (n (k + 1)) * a * (1 - Q (n (k + 2)))‖ < δ / 2 ^ (k + 6))
    (gP : ℕ → ℕ) (hgP_mono : StrictMono gP) (hgP0 : 0 < gP 0)
    (hP_sub : ∀ k : ℕ, hilbertBlockProj b gP k = Q (n (k + 1)) - Q (n k))
    (g₀ : ℕ → ℕ) (hg₀_mono : StrictMono g₀) (hg₀0 : 0 < g₀ 0)
    (hE₀_eq : ∀ m : ℕ, hilbertBlockProj b g₀ m =
      hilbertBlockProj b gP (2 * m) + hilbertBlockProj b gP (2 * m + 1))
    (a₀ : H →L[ℂ] H) (ha₀_norm : ‖a₀‖ ≤ ‖a‖)
    (ha₀_proj : ∀ m : ℕ,
      hilbertBlockProj b g₀ m * a₀ = hilbertBlockProj b g₀ m * a * hilbertBlockProj b g₀ m ∧
      a₀ * hilbertBlockProj b g₀ m = hilbertBlockProj b g₀ m * a * hilbertBlockProj b g₀ m)
    (g₁ : ℕ → ℕ) (hg₁_mono : StrictMono g₁) (hg₁0 : 0 < g₁ 0)
    (hE₁_zero : hilbertBlockProj b g₁ 0 = hilbertBlockProj b gP 0)
    (hE₁_succ : ∀ m : ℕ, hilbertBlockProj b g₁ (m + 1) =
      hilbertBlockProj b gP (2 * m + 1) + hilbertBlockProj b gP (2 * m + 2))
    (a₁ : H →L[ℂ] H) (ha₁_norm : ‖a₁‖ ≤ 2 * ‖a‖)
    (ha₁_proj : ∀ k : ℕ,
      hilbertBlockProj b g₁ k * a₁ =
        (match k with
          | 0 => 0
          | m + 1 => hilbertBlockProj b gP (2 * m + 2) * a * hilbertBlockProj b gP (2 * m + 1) +
              hilbertBlockProj b gP (2 * m + 1) * a * hilbertBlockProj b gP (2 * m + 2)) ∧
      a₁ * hilbertBlockProj b g₁ k =
        (match k with
          | 0 => 0
          | m + 1 => hilbertBlockProj b gP (2 * m + 2) * a * hilbertBlockProj b gP (2 * m + 1) +
              hilbertBlockProj b gP (2 * m + 1) * a * hilbertBlockProj b gP (2 * m + 2))) :
    ∃ (g₀' g₁' : ℕ → ℕ) (a₀' a₁' : H →L[ℂ] H),
      (StrictMono g₀' ∧ 0 < g₀' 0) ∧ (StrictMono g₁' ∧ 0 < g₁' 0) ∧
      a₀' ∈ blockDiagonalSubalgebra b g₀' ∧ a₁' ∈ blockDiagonalSubalgebra b g₁' ∧
      IsCompactOperator ((a - a₀' - a₁' : H →L[ℂ] H) : H → H) ∧
      ‖a₀'‖ ≤ 2 * ‖a‖ ∧ ‖a₁'‖ ≤ 2 * ‖a‖ ∧ ‖a - a₀' - a₁'‖ < δ / 2 := by
  -- Step 1: Compute the action of `a₀` and `a₁` on each fine block projection `P k`.
  let P : ℕ → H →L[ℂ] H := hilbertBlockProj b gP
  have hP_sub' : ∀ k : ℕ, P k = Q (n (k + 1)) - Q (n k) := hP_sub
  have hP_orth : ∀ {j k : ℕ}, j ≠ k → P j * P k = 0 := fun h ↦
    hilbertBlockProj_mul_of_ne b hgP_mono.monotone h
  have hQ_sum : ∀ K : ℕ, ∑ j ∈ Finset.range K, P j = Q (n K) := fun K ↦ by
    induction K with
    | zero => rw [Finset.range_zero, Finset.sum_empty, hn0, hQ0]
    | succ K ih => rw [Finset.sum_range_succ, ih, hP_sub' K, add_sub_cancel]
  have hQ_P_self : ∀ k : ℕ, Q (n (k + 1)) * P k = P k := fun k ↦ by
    rw [← hQ_sum (k + 1), Finset.sum_mul, Finset.sum_eq_single k
      (fun j _ hjk ↦ hP_orth hjk) (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) h)]
    exact hilbertBlockProj_mul_self b gP k
  have hQ_P_zero : ∀ k : ℕ, Q (n k) * P k = 0 := fun k ↦ by
    rw [← hQ_sum k, Finset.sum_mul]
    exact Finset.sum_eq_zero fun j hj ↦ hP_orth (Nat.ne_of_lt (Finset.mem_range.mp hj))
  have ha₀_P_even : ∀ m : ℕ, a₀ * P (2 * m) = (P (2 * m) + P (2 * m + 1)) * a * P (2 * m) :=
    fun m ↦ by
      have he : hilbertBlockProj b g₀ m * P (2 * m) = P (2 * m) := by
        rw [hE₀_eq m, add_mul, hilbertBlockProj_mul_self, hP_orth (by omega), add_zero]
      calc a₀ * P (2 * m) = a₀ * (hilbertBlockProj b g₀ m * P (2 * m)) := by rw [he]
        _ = (a₀ * hilbertBlockProj b g₀ m) * P (2 * m) := (mul_assoc _ _ _).symm
        _ = hilbertBlockProj b g₀ m * a * (hilbertBlockProj b g₀ m * P (2 * m)) := by
          rw [(ha₀_proj m).2, mul_assoc]
        _ = (P (2 * m) + P (2 * m + 1)) * a * P (2 * m) := by rw [he, hE₀_eq m]
  have ha₀_P_odd : ∀ m : ℕ, a₀ * P (2 * m + 1) =
      (P (2 * m) + P (2 * m + 1)) * a * P (2 * m + 1) := fun m ↦ by
    have he : hilbertBlockProj b g₀ m * P (2 * m + 1) = P (2 * m + 1) := by
      rw [hE₀_eq m, add_mul, hP_orth (by omega), hilbertBlockProj_mul_self, zero_add]
    calc a₀ * P (2 * m + 1) = (a₀ * hilbertBlockProj b g₀ m) * P (2 * m + 1) := by
            rw [mul_assoc, he]
      _ = hilbertBlockProj b g₀ m * a * (hilbertBlockProj b g₀ m * P (2 * m + 1)) := by
            rw [(ha₀_proj m).2, mul_assoc]
      _ = (P (2 * m) + P (2 * m + 1)) * a * P (2 * m + 1) := by rw [he, hE₀_eq m]
  have ha₁_P0 : a₁ * P 0 = 0 := by
    have := (ha₁_proj 0).2; rwa [hE₁_zero] at this
  have ha₁_P_odd : ∀ m : ℕ, a₁ * P (2 * m + 1) = P (2 * m + 2) * a * P (2 * m + 1) := fun m ↦ by
    have he : hilbertBlockProj b g₁ (m + 1) * P (2 * m + 1) = P (2 * m + 1) := by
      rw [hE₁_succ m, add_mul, hilbertBlockProj_mul_self, hP_orth (by omega), add_zero]
    calc a₁ * P (2 * m + 1) = (a₁ * hilbertBlockProj b g₁ (m + 1)) * P (2 * m + 1) := by
            rw [mul_assoc, he]
      _ = (P (2 * m + 2) * a * P (2 * m + 1) + P (2 * m + 1) * a * P (2 * m + 2)) *
            P (2 * m + 1) := by rw [(ha₁_proj (m + 1)).2]
      _ = P (2 * m + 2) * a * P (2 * m + 1) := by
            rw [add_mul, mul_assoc (P (2 * m + 2) * a), hilbertBlockProj_mul_self,
              mul_assoc (P (2 * m + 1) * a), hP_orth (by omega), mul_zero, add_zero]
  have ha₁_P_even : ∀ m : ℕ, a₁ * P (2 * m + 2) = P (2 * m + 1) * a * P (2 * m + 2) := fun m ↦ by
    have he : hilbertBlockProj b g₁ (m + 1) * P (2 * m + 2) = P (2 * m + 2) := by
      rw [hE₁_succ m, add_mul, hP_orth (by omega), hilbertBlockProj_mul_self, zero_add]
    calc a₁ * P (2 * m + 2) = (a₁ * hilbertBlockProj b g₁ (m + 1)) * P (2 * m + 2) := by
            rw [mul_assoc, he]
      _ = (P (2 * m + 2) * a * P (2 * m + 1) + P (2 * m + 1) * a * P (2 * m + 2)) *
            P (2 * m + 2) := by rw [(ha₁_proj (m + 1)).2]
      _ = P (2 * m + 1) * a * P (2 * m + 2) := by
            rw [add_mul, mul_assoc (P (2 * m + 2) * a), hP_orth (by omega), mul_zero, zero_add,
              mul_assoc (P (2 * m + 1) * a), hilbertBlockProj_mul_self]
  -- Step 2: Express the blockwise remainder `R k = (a - a₀ - a₁) * P k` via tail projections.
  let R : ℕ → H →L[ℂ] H := fun k ↦ (a - a₀ - a₁) * P k
  have hR_eq : ∀ k : ℕ, R k = (1 - Q (n (k + 2))) * a * P k + Q (n (k - 1)) * a * P k := fun k ↦ by
    have hsum_mid : (a₀ + a₁) * P k = (Q (n (k + 2)) - Q (n (k - 1))) * a * P k := by
      rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
      · cases m with
        | zero =>
          have h0 := ha₀_P_even 0
          simp only [Nat.mul_zero] at h0 ⊢
          rw [add_mul, h0, ha₁_P0, add_zero, Nat.zero_add, Nat.zero_sub, hn0, hQ0, sub_zero,
            hP_sub' 0, hP_sub' 1, hn0, hQ0, sub_zero, add_sub_cancel]
        | succ m =>
          have hk2 : 2 * (m + 1) = 2 * m + 2 := by ring
          have hev := ha₀_P_even (m + 1)
          rw [hk2] at hev ⊢
          rw [add_mul, hev, ha₁_P_even m]
          simp only [show 2 * m + 2 - 1 = 2 * m + 1 by omega,
            show 2 * m + 2 + 2 = 2 * m + 4 by omega]
          rw [hP_sub' (2 * m + 2), hP_sub' (2 * m + 3), hP_sub' (2 * m + 1)]
          simp only [show 2 * m + 2 + 1 = 2 * m + 3 by omega,
            show 2 * m + 3 + 1 = 2 * m + 4 by omega, show 2 * m + 1 + 1 = 2 * m + 2 by omega]
          noncomm_ring
      · rw [add_mul, ha₀_P_odd m, ha₁_P_odd m]
        simp only [show 2 * m + 1 - 1 = 2 * m by omega, show 2 * m + 1 + 2 = 2 * m + 3 by omega]
        rw [hP_sub' (2 * m), hP_sub' (2 * m + 1), hP_sub' (2 * m + 2)]
        simp only [show 2 * m + 1 + 1 = 2 * m + 2 by omega,
          show 2 * m + 2 + 1 = 2 * m + 3 by omega]
        noncomm_ring
    dsimp only [R]
    rw [show a - a₀ - a₁ = a - (a₀ + a₁) by abel, sub_mul, hsum_mid]
    noncomm_ring
  -- Step 3: Show each `R k` is compact with geometric norm decay and sum to `a - a₀ - a₁`.
  have hR_cpt : ∀ k : ℕ, IsCompactOperator ((R k) : H → H) := fun k ↦ by
    have hfr : (R k : H →ₗ[ℂ] H).HasFiniteRange := by
      have : FiniteDimensional ℂ (LinearMap.range (P k : H →ₗ[ℂ] H)) :=
        (Submodule.fg_iff_finiteDimensional _).mp (hasFiniteRange_hilbertBlockProj b gP k)
      have hle : LinearMap.range (R k : H →ₗ[ℂ] H) ≤
          (LinearMap.range (P k : H →ₗ[ℂ] H)).map ((a - a₀ - a₁) : H →ₗ[ℂ] H) := by
        rintro y ⟨x, rfl⟩; exact ⟨P k x, LinearMap.mem_range_self _ x, rfl⟩
      exact (Submodule.fg_iff_finiteDimensional _).mpr (Submodule.finiteDimensional_of_le hle)
    exact hfr.isCompactOperator
  have hR_norm : ∀ k : ℕ, ‖R k‖ ≤ (δ / 4) / 2 / 2 ^ k := fun k ↦ by
    have ht1 : ‖(1 - Q (n (k + 2))) * a * P k‖ ≤ δ / 2 ^ (k + 6) := by
      rw [← hQ_P_self k, ← mul_assoc ((1 - Q (n (k + 2))) * a)]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (norm_hilbertBlockProj_le b gP k)).trans
          (hn_tail1 k).le)
    have ht2 : ‖Q (n (k - 1)) * a * P k‖ ≤ δ / 2 ^ (k + 4) := by
      match k with
      | 0 => simp only [Nat.zero_sub, hn0, hQ0, zero_mul, norm_zero]; positivity
      | 1 => simp only [Nat.sub_self, hn0, hQ0, zero_mul, norm_zero]; positivity
      | j + 2 =>
        have h1P : (1 - Q (n (j + 2))) * P (j + 2) = P (j + 2) := by
          rw [sub_mul, one_mul, hQ_P_zero (j + 2), sub_zero]
        change ‖Q (n (j + 1)) * a * P (j + 2)‖ ≤ δ / 2 ^ (j + 6)
        rw [← h1P, ← mul_assoc (Q (n (j + 1)) * a)]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_of_le_one_right (norm_nonneg _) (norm_hilbertBlockProj_le b gP (j + 2))).trans
            (hn_tail2 j).le)
    rw [hR_eq k]
    refine (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans ?_)
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    rw [pow_add, pow_add]; field_simp; linarith [hδ]
  have hgeom : HasSum (fun k : ℕ ↦ (δ / 4) / 2 / 2 ^ k) (δ / 4) := hasSum_geometric_two' (δ / 4)
  have hsummR : Summable R := .of_norm_bounded hgeom.summable hR_norm
  let K : H →L[ℂ] H := ∑' k : ℕ, R k
  have hK_norm : ‖K‖ ≤ δ / 4 :=
    hsummR.hasSum.norm_le_of_bounded hgeom hR_norm
  have hK_cpt : IsCompactOperator (K : H → H) := by
    refine isCompactOperator_of_tendsto hsummR.hasSum.tendsto_sum_nat
      (Filter.Eventually.of_forall fun N ↦ ?_)
    induction N with
    | zero => simpa using isCompactOperator_zero
    | succ N ih => rw [Finset.sum_range_succ]; exact ih.add (hR_cpt N)
  have hrem_eq : a - a₀ - a₁ = K := by
    ext x
    have h1 : HasSum (fun k : ℕ ↦ R k x) (K x) :=
      hsummR.hasSum.mapL (ContinuousLinearMap.apply ℂ H x)
    have h2 : HasSum (fun k : ℕ ↦ R k x) ((a - a₀ - a₁) x) :=
      (hasSum_hilbertBlockProj b hgP_mono hgP0 x).mapL (a - a₀ - a₁)
    exact h2.unique h1
  refine ⟨g₀, g₁, a₀, a₁, ⟨hg₀_mono, hg₀0⟩, ⟨hg₁_mono, hg₁0⟩,
    fun m ↦ (ha₀_proj m).1.trans (ha₀_proj m).2.symm,
    fun k ↦ (ha₁_proj k).1.trans (ha₁_proj k).2.symm,
    hrem_eq ▸ hK_cpt, ha₀_norm.trans (by linarith [norm_nonneg a]), ha₁_norm,
    by rw [hrem_eq]; linarith⟩

/-- **Compact tridiagonal block-diagonal stratification**: for any countable Hilbert basis `b` of
`H`, any `a : H →L[ℂ] H`, and any `δ > 0`, there exist strictly monotone functions `g₀, g₁` with
`0 < g₀ 0` and `0 < g₁ 0` and block-diagonal operators `a₀ ∈ blockDiagonalSubalgebra b g₀` and
`a₁ ∈ blockDiagonalSubalgebra b g₁` of norm at most `2 * ‖a‖` such that `a - a₀ - a₁` is compact
with `‖a - a₀ - a₁‖ < δ / 2`. -/
theorem exists_blockDiagonal_stratification_compact
    (b : HilbertBasis ℕ ℂ H) (a : H →L[ℂ] H) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (g₀ g₁ : ℕ → ℕ) (a₀ a₁ : H →L[ℂ] H),
      (StrictMono g₀ ∧ 0 < g₀ 0) ∧
      (StrictMono g₁ ∧ 0 < g₁ 0) ∧
      a₀ ∈ blockDiagonalSubalgebra b g₀ ∧
      a₁ ∈ blockDiagonalSubalgebra b g₁ ∧
      IsCompactOperator ((a - a₀ - a₁ : H →L[ℂ] H) : H → H) ∧
      ‖a₀‖ ≤ 2 * ‖a‖ ∧
      ‖a₁‖ ≤ 2 * ‖a‖ ∧
      ‖a - a₀ - a₁‖ < δ / 2 := by
  classical
  -- Step 1: Inductively select rapidly growing cutoffs `n k` with geometric off-band tails.
  let Q : ℕ → H →L[ℂ] H := fun m ↦ hilbertBlockProj b (fun _ ↦ m) 0
  have hQ0 : Q 0 = 0 := by ext x; simp [Q, hilbertBlockProj_apply]
  have hstep : ∀ (k prev : ℕ), ∃ M : ℕ, 3 * prev + 1 ≤ M ∧
      ‖(1 - Q M) * a * Q prev‖ < δ / 2 ^ (k + 6) ∧
      ‖Q prev * a * (1 - Q M)‖ < δ / 2 ^ (k + 6) := fun k prev ↦ by
    have hε : 0 < δ / 2 ^ (k + 6) := by positivity
    have ht1 : ∀ᶠ M in atTop, ‖(1 - Q M) * a * Q prev‖ < δ / 2 ^ (k + 6) :=
      (prefixProj_tail_tendsto b a prev).eventually (isOpen_Iio.mem_nhds hε)
    have ht2 : ∀ᶠ M in atTop, ‖Q prev * a * (1 - Q M)‖ < δ / 2 ^ (k + 6) := by
      have hstar := (prefixProj_tail_tendsto b (star a) prev).eventually (isOpen_Iio.mem_nhds hε)
      filter_upwards [hstar] with M hM
      have heq : star (Q prev * a * (1 - Q M)) = (1 - Q M) * star a * Q prev := by
        simp [Q, star_mul, star_sub, mul_assoc]
      rwa [← norm_star, heq]
    rcases ((Filter.eventually_ge_atTop (3 * prev + 1)).and (ht1.and ht2)).exists with ⟨M, hM⟩
    exact ⟨M, hM.1, hM.2.1, hM.2.2⟩
  let nextIdx (k prev : ℕ) : ℕ := Classical.choose (hstep k prev)
  let nAux : ℕ → ℕ := Nat.rec 1 fun k prev ↦ nextIdx k prev
  let n : ℕ → ℕ := fun k ↦ match k with | 0 => 0 | k + 1 => nAux k
  have hn_growth : ∀ k : ℕ, 3 * n k + 1 ≤ n (k + 1) := fun k ↦ by
    cases k with
    | zero => simp [n, nAux]
    | succ j => exact (Classical.choose_spec (hstep j (nAux j))).1
  have hn_tail1 : ∀ k : ℕ, ‖(1 - Q (n (k + 2))) * a * Q (n (k + 1))‖ < δ / 2 ^ (k + 6) :=
    fun k ↦ (Classical.choose_spec (hstep k (nAux k))).2.1
  have hn_tail2 : ∀ k : ℕ, ‖Q (n (k + 1)) * a * (1 - Q (n (k + 2)))‖ < δ / 2 ^ (k + 6) :=
    fun k ↦ (Classical.choose_spec (hstep k (nAux k))).2.2
  -- Step 2: Interpolate strictly monotone growth functions `gP`, `g₀`, and `g₁`.
  obtain ⟨gP, hgP_mono, hgP0, hgP_iter⟩ := exists_strictMono_iterate_eq (d := n) rfl
    (by simp [n, nAux]) (fun k ↦ by
      have h1 := hn_growth k; have h2 := hn_growth (k + 1)
      rw [show k + 1 + 1 = k + 2 from rfl] at h2 ⊢; omega)
  let d₀ : ℕ → ℕ := fun m ↦ n (2 * m)
  obtain ⟨g₀, hg₀_mono, hg₀0, hg₀_iter⟩ := exists_strictMono_iterate_eq (d := d₀) rfl
    (by
      have h1 : 3 * n 1 + 1 ≤ n 2 := hn_growth 1
      change 0 < n 2
      omega)
    (fun m ↦ by
      have ha : 3 * n (2 * m) + 1 ≤ n (2 * m + 1) := hn_growth (2 * m)
      have hb : 3 * n (2 * m + 1) + 1 ≤ n (2 * m + 2) := hn_growth (2 * m + 1)
      have hc : 3 * n (2 * m + 2) + 1 ≤ n (2 * m + 3) := hn_growth (2 * m + 2)
      have hd : 3 * n (2 * m + 3) + 1 ≤ n (2 * m + 4) := hn_growth (2 * m + 3)
      change n (2 * (m + 1)) - n (2 * m) ≤ n (2 * (m + 2)) - n (2 * (m + 1))
      rw [show 2 * (m + 1) = 2 * m + 2 from by ring, show 2 * (m + 2) = 2 * m + 4 from by ring]
      omega)
  let d₁ : ℕ → ℕ := fun k ↦ match k with | 0 => 0 | m + 1 => n (2 * m + 1)
  obtain ⟨g₁, hg₁_mono, hg₁0, hg₁_iter⟩ := exists_strictMono_iterate_eq (d := d₁) rfl
    (by simp [d₁, n, nAux])
    (fun k ↦ by
      cases k with
      | zero =>
        have ha : 3 * n 0 + 1 ≤ n 1 := hn_growth 0
        have hb : 3 * n 1 + 1 ≤ n 2 := hn_growth 1
        have hc : 3 * n 2 + 1 ≤ n 3 := hn_growth 2
        change n 1 - n 0 ≤ n 3 - n 1
        have hn0' : n 0 = 0 := rfl
        omega
      | succ m =>
        have ha : 3 * n (2 * m + 1) + 1 ≤ n (2 * m + 2) := hn_growth (2 * m + 1)
        have hb : 3 * n (2 * m + 2) + 1 ≤ n (2 * m + 3) := hn_growth (2 * m + 2)
        have hc : 3 * n (2 * m + 3) + 1 ≤ n (2 * m + 4) := hn_growth (2 * m + 3)
        have hd : 3 * n (2 * m + 4) + 1 ≤ n (2 * m + 5) := hn_growth (2 * m + 4)
        change n (2 * (m + 1) + 1) - n (2 * m + 1) ≤ n (2 * (m + 2) + 1) - n (2 * (m + 1) + 1)
        rw [show 2 * (m + 1) + 1 = 2 * m + 3 from by ring,
          show 2 * (m + 2) + 1 = 2 * m + 5 from by ring]
        omega)
  -- Step 3: Build the staggered block-diagonal operators `a₀` and `a₁` via `exists_sotBlockSum`.
  let P : ℕ → H →L[ℂ] H := hilbertBlockProj b gP
  have hP_sub : ∀ k : ℕ, P k = Q (n (k + 1)) - Q (n k) := fun k ↦ by
    simpa only [P, Q, hgP_iter] using hilbertBlockProj_eq_sub_prefixProj b hgP_mono.monotone k
  let E₀ : ℕ → H →L[ℂ] H := hilbertBlockProj b g₀
  have hE₀_eq : ∀ m : ℕ, E₀ m = P (2 * m) + P (2 * m + 1) := fun m ↦ by
    dsimp only [E₀]
    rw [hilbertBlockProj_eq_sub_prefixProj b hg₀_mono.monotone m, hg₀_iter, hg₀_iter,
      hP_sub (2 * m), hP_sub (2 * m + 1)]
    dsimp only [d₀, Q]; rw [show 2 * (m + 1) = 2 * m + 2 from by ring]; abel
  let E₁ : ℕ → H →L[ℂ] H := hilbertBlockProj b g₁
  have hE₁_zero : E₁ 0 = P 0 := by
    dsimp only [E₁]
    rw [hilbertBlockProj_eq_sub_prefixProj b hg₁_mono.monotone 0, hg₁_iter, hg₁_iter, hP_sub 0]
  have hE₁_succ : ∀ m : ℕ, E₁ (m + 1) = P (2 * m + 1) + P (2 * m + 2) := fun m ↦ by
    dsimp only [E₁]
    rw [hilbertBlockProj_eq_sub_prefixProj b hg₁_mono.monotone (m + 1), hg₁_iter, hg₁_iter,
      hP_sub (2 * m + 1), hP_sub (2 * m + 2)]
    change Q (n (2 * (m + 1) + 1)) - Q (n (2 * m + 1)) =
      (Q (n (2 * m + 1 + 1)) - Q (n (2 * m + 1))) + (Q (n (2 * m + 2 + 1)) - Q (n (2 * m + 2)))
    rw [show 2 * (m + 1) + 1 = 2 * m + 3 from by ring]; abel
  obtain ⟨a₀, _, ha₀_norm, ha₀_proj⟩ := exists_sotBlockSum (E := E₀)
    (isSelfAdjoint_hilbertBlockProj b g₀) (hilbertBlockProj_mul_self b g₀)
    (fun _ _ h ↦ hilbertBlockProj_mul_of_ne b hg₀_mono.monotone h) (norm_nonneg a)
    (T := fun m ↦ E₀ m * a * E₀ m)
    (fun m ↦ by rw [← mul_assoc, ← mul_assoc, hilbertBlockProj_mul_self])
    (fun m ↦ by rw [mul_assoc, hilbertBlockProj_mul_self])
    (fun m ↦ norm_mul_mul_le_of_norm_le_one
      (norm_hilbertBlockProj_le b g₀ m) (norm_hilbertBlockProj_le b g₀ m))
  let T₁ : ℕ → H →L[ℂ] H := fun k ↦ match k with
    | 0 => 0
    | m + 1 => P (2 * m + 2) * a * P (2 * m + 1) + P (2 * m + 1) * a * P (2 * m + 2)
  have hP_orth : ∀ {j k : ℕ}, j ≠ k → P j * P k = 0 := fun h ↦
    hilbertBlockProj_mul_of_ne b hgP_mono.monotone h
  obtain ⟨a₁, _, ha₁_norm, ha₁_proj⟩ := exists_sotBlockSum (E := E₁)
    (isSelfAdjoint_hilbertBlockProj b g₁) (hilbertBlockProj_mul_self b g₁)
    (fun _ _ h ↦ hilbertBlockProj_mul_of_ne b hg₁_mono.monotone h)
    (by positivity : 0 ≤ 2 * ‖a‖) (T := T₁)
    (fun k ↦ by
      cases k with
      | zero => simp [T₁]
      | succ m =>
        dsimp only [T₁]; rw [hE₁_succ m, mul_add]
        have h1 : (P (2 * m + 1) + P (2 * m + 2)) * P (2 * m + 2) = P (2 * m + 2) := by
          rw [add_mul, hP_orth (by omega), hilbertBlockProj_mul_self, zero_add]
        have h2 : (P (2 * m + 1) + P (2 * m + 2)) * P (2 * m + 1) = P (2 * m + 1) := by
          rw [add_mul, hilbertBlockProj_mul_self, hP_orth (by omega), add_zero]
        rw [← mul_assoc _ (P (2 * m + 2) * a), ← mul_assoc _ (P (2 * m + 2)), h1,
          ← mul_assoc _ (P (2 * m + 1) * a), ← mul_assoc _ (P (2 * m + 1)), h2])
    (fun k ↦ by
      cases k with
      | zero => simp [T₁]
      | succ m =>
        dsimp only [T₁]; rw [hE₁_succ m, add_mul]
        have h1 : P (2 * m + 1) * (P (2 * m + 1) + P (2 * m + 2)) = P (2 * m + 1) := by
          rw [mul_add, hilbertBlockProj_mul_self, hP_orth (by omega), add_zero]
        have h2 : P (2 * m + 2) * (P (2 * m + 1) + P (2 * m + 2)) = P (2 * m + 2) := by
          rw [mul_add, hP_orth (by omega), hilbertBlockProj_mul_self, zero_add]
        rw [mul_assoc (P (2 * m + 2) * a), h1, mul_assoc (P (2 * m + 1) * a), h2])
    (fun k ↦ by
      cases k with
      | zero => simp [T₁]
      | succ m =>
        dsimp only [T₁]
        have h1 := norm_mul_mul_le_of_norm_le_one (a := a)
          (norm_hilbertBlockProj_le b gP (2 * m + 2)) (norm_hilbertBlockProj_le b gP (2 * m + 1))
        have h2 := norm_mul_mul_le_of_norm_le_one (a := a)
          (norm_hilbertBlockProj_le b gP (2 * m + 1)) (norm_hilbertBlockProj_le b gP (2 * m + 2))
        exact (norm_add_le _ _).trans (by linarith))
  -- Step 4: Conclude compactness and norm bound of `a - a₀ - a₁`.
  exact exists_blockDiagonal_remainder_aux b a hδ Q hQ0 n rfl hn_tail1 hn_tail2
    gP hgP_mono hgP0 hP_sub g₀ hg₀_mono hg₀0 hE₀_eq a₀ ha₀_norm ha₀_proj
    g₁ hg₁_mono hg₁0 hE₁_zero hE₁_succ a₁ ha₁_norm ha₁_proj

/-- The linear span of the union of `blockDiagonalSubalgebra b g` over all strictly monotone `g`
with `0 < g 0` is norm-dense in `H →L[ℂ] H`. -/
theorem dense_span_iUnion_blockDiagonalSubalgebra (b : HilbertBasis ℕ ℂ H) :
    Dense (Submodule.span ℂ
      (⋃ g : {g : ℕ → ℕ // StrictMono g ∧ 0 < g 0},
        (blockDiagonalSubalgebra b g.1 : Set (H →L[ℂ] H))) : Set (H →L[ℂ] H)) := by
  rw [Metric.dense_iff]
  intro a ε hε
  obtain ⟨g₀, g₁, a₀, a₁, hg₀, hg₁, ha₀, ha₁, -, -, -, hdist⟩ :=
    exists_blockDiagonal_stratification_compact b a hε
  refine ⟨a₀ + a₁, ⟨?_, ?_⟩⟩
  · rw [Metric.mem_ball, dist_comm, dist_eq_norm, show a - (a₀ + a₁) = a - a₀ - a₁ by abel]
    exact hdist.trans (half_lt_self hε)
  · refine Submodule.add_mem _ (Submodule.subset_span ?_) (Submodule.subset_span ?_)
    · exact Set.mem_iUnion.mpr ⟨⟨g₀, hg₀⟩, ha₀⟩
    · exact Set.mem_iUnion.mpr ⟨⟨g₁, hg₁⟩, ha₁⟩

/-- The topological closure of the linear span of the union of `blockDiagonalSubalgebra b g` over
all strictly monotone `g` with `0 < g 0` equals `⊤`. -/
theorem topologicalClosure_span_iUnion_blockDiagonalSubalgebra (b : HilbertBasis ℕ ℂ H) :
    (Submodule.span ℂ
      (⋃ g : {g : ℕ → ℕ // StrictMono g ∧ 0 < g 0},
        (blockDiagonalSubalgebra b g.1 : Set (H →L[ℂ] H)))).topologicalClosure = ⊤ := by
  let S : Submodule ℂ (H →L[ℂ] H) := Submodule.span ℂ
    (⋃ g : {g : ℕ → ℕ // StrictMono g ∧ 0 < g 0},
      (blockDiagonalSubalgebra b g.1 : Set (H →L[ℂ] H)))
  have hcl : (S.topologicalClosure : Set (H →L[ℂ] H)) = Set.univ := by
    rw [S.topologicalClosure_coe]
    exact (dense_span_iUnion_blockDiagonalSubalgebra b).closure_eq
  exact SetLike.ext' (by rw [hcl, Submodule.top_coe])

end BlockDiagonalStratification

end PaperLib.CStarAlgebra
