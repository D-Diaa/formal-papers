/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.BilinearForm.BinaryHeisenberg
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.Trace.Defs

import Mathlib.FieldTheory.Finite.Trace
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Kerdock Sets, Calderbank–Cameron–Kantor–Seidel Construction, and Projective $2$-Designs

This module develops, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), the
theory of binary Kerdock sets of skew-symmetric matrices over `ZMod 2`, their parity obstruction,
the induced maximal systems of `2 ^ (k - 1) + 1` real mutually unbiased orthonormal bases and
projective `2`-designs in `EuclideanSpace ℝ (Fin k → ZMod 2)`, and the explicit Galois-field
construction of Calderbank, Cameron, Kantor, and Seidel (CCKS):

1. **Kerdock sets, upper bounds, and odd-dimension nonexistence** (`namespace Matrix`):
   the predicate `Matrix.IsKerdockSet` for families of `2 ^ (k - 1)` skew-symmetric `k × k`
   matrices over `ZMod 2` with pairwise invertible sums, the universal cardinality upper bound
   `Matrix.card_le_two_pow_sub_one_of_isSkewSymmZModTwo` (`S.card ≤ 2 ^ (k - 1)` for `1 ≤ k`),
   the singularity of skew-symmetric `ZMod 2` matrices in odd dimension
   (`Matrix.not_isUnit_of_isSkewSymmZModTwo_of_odd`), and the nonexistence of Kerdock sets for odd
   `k ≥ 3` (`Matrix.not_isKerdockSet_of_odd`).
2. **Kerdock mutually unbiased bases and projective `2`-designs**
   (`namespace InnerProductGeometry`): the `Option K`-indexed family `kerdockMUBFamily K` combining
   the standard coordinate basis with the Kerdock bases `{kerdockVec M}`, mutual unbiasedness
   `isMutuallyUnbiasedBases_kerdockMUBFamily`, and the projective `2`-design theorem
   `isProjectiveDesign_two_kerdockMUBFamily`.
3. **Standard Calderbank–Cameron–Kantor–Seidel (CCKS) construction** (`namespace Matrix`):
   Frobenius invariance `trace_sq_eq_trace` of the finite-field trace to `ZMod 2`, the symmetric
   nondegenerate pairing `ccksPairing` and linear operators `ccksMap s` on
   `GaloisField 2 (k - 1) × ZMod 2`, isotropy `ccksPairing_self_ccksMap`, self-adjointness
   `ccksPairing_ccksMap_symm`, kernel triviality `ker_ccksMap_sub_eq_bot` for `r ≠ s` when `k ≥ 2`
   is even, the basis-indexed matrices `ccksMatrix B s` and Kerdock sets `ccksKerdockSet B`
   (`isKerdockSet_ccksKerdockSet`), and the canonical `standardKerdockSet`
   (`isKerdockSet_standardKerdockSet`).
4. **Concrete positive and negative classifications** at `k = 2` and `k = 3`:
   identification `standardKerdockSet 2 _ = {0, skewSwapZModTwo}` yielding `3` mutually unbiased
   bases (`12` unit vectors) forming a projective `2`-design in `ℝ⁴`, non-vacuity and uniqueness on
   `Fin 2`, and universal nonexistence `not_isKerdockSet_fin_three` at `k = 3`.

## Main definitions

* `Matrix.IsKerdockSet`: predicate for a `Finset` of `2 ^ (k - 1)` skew-symmetric `k × k` matrices
  over `ZMod 2` whose pairwise sums are units.
* `InnerProductGeometry.kerdockMUBFamily`: the `Option K`-indexed system of `|K| + 1` orthonormal
  bases combining the standard basis with `{kerdockVec M.1}`.
* `Matrix.ccksPairing`: the symmetric nondegenerate `ZMod 2`-bilinear pairing
  `(x, α) ⬝ (y, β) = Algebra.trace (ZMod 2) _ (x * y) + α * β` on
  `GaloisField 2 (k - 1) × ZMod 2`.
* `Matrix.ccksMap`: the `ZMod 2`-linear operator
  `(x, α) ↦ (s ^ 2 * x + tr(s * x) • s + α • s, tr(s * x))`.
* `Matrix.ccksMatrix`: Gram-adjoint matrix `(B i) ⬝ (ccksMap s (B j))` relative to an
  `𝔽₂`-basis `B` of `GaloisField 2 (k - 1) × ZMod 2`.
* `Matrix.ccksKerdockSet`, `Matrix.ccksBasis`, `Matrix.standardKerdockSet`: the CCKS family of
  matrices and its canonical `ccksBasis` realization.
* `Matrix.kerdockSetFinTwo`: the explicit `2`-element Kerdock set `{0, skewSwapZModTwo}` at `k = 2`.

## Main results

* `Matrix.card_le_two_pow_sub_one_of_isSkewSymmZModTwo`: any pairwise invertible family of
  skew-symmetric `k × k` matrices over `ZMod 2` (`1 ≤ k`) has cardinality at most `2 ^ (k - 1)`.
* `Matrix.not_isUnit_of_isSkewSymmZModTwo_of_odd`, `Matrix.not_isKerdockSet_of_odd`: parity
  obstruction ruling out invertible skew-symmetric matrices in odd dimension and Kerdock sets for
  odd `k ≥ 3`.
* `InnerProductGeometry.isMutuallyUnbiasedBases_kerdockMUBFamily`,
  `InnerProductGeometry.isProjectiveDesign_two_kerdockMUBFamily`: every Kerdock set yields
  `2 ^ (k - 1) + 1` real mutually unbiased orthonormal bases forming a projective `2`-design.
* `Matrix.trace_sq_eq_trace`, `Matrix.trace_one_galoisField_two`, `Matrix.finrank_ccksSpace`:
  Frobenius invariance of the finite-field trace over `ZMod 2`, odd-degree `tr(1) = 1`, and
  dimension of the CCKS space.
* `Matrix.isSymm_ccksPairing`, `Matrix.nondegenerate_ccksPairing`,
  `Matrix.ccksPairing_self_ccksMap`, `Matrix.ccksPairing_ccksMap_symm`,
  `Matrix.ker_ccksMap_sub_eq_bot`, `Matrix.injective_ccksMap`: algebraic and kernel properties of
  the CCKS operators.
* `Matrix.isSkewSymmZModTwo_ccksMatrix`, `Matrix.injective_ccksMatrix`,
  `Matrix.isUnit_ccksMatrix_add`, `Matrix.isKerdockSet_ccksKerdockSet`,
  `Matrix.isKerdockSet_standardKerdockSet`: proof that `ccksKerdockSet B` and
  `standardKerdockSet k hk2` are Kerdock sets for every even `k ≥ 2`.
* `InnerProductGeometry.isMutuallyUnbiasedBases_standardKerdockSet`,
  `InnerProductGeometry.isProjectiveDesign_two_standardKerdockSet`: explicit MUBs and projective
  `2`-designs in every even dimension `k ≥ 2`.
* `Matrix.isKerdockSet_kerdockSetFinTwo`, `Matrix.eq_kerdockSetFinTwo_of_isKerdockSet`,
  `Matrix.standardKerdockSet_two_eq`, `Matrix.not_isKerdockSet_fin_three`,
  `Matrix.not_isKerdockSet_standardKerdockSet_three`,
  `InnerProductGeometry.isProjectiveDesign_two_standardKerdockSet_two`: classification at `k = 2`
  and sharpness/impossibility results at `k = 3`.

## References

* A. R. Calderbank, P. J. Cameron, W. M. Kantor, and J. J. Seidel, *$\mathbb{Z}_4$-Kerdock codes,
  orthogonal spreads, and extremal Euclidean line-sets*, Proc. London Math. Soc. **75** (1997),
  no. 2, 436–480, `doi:10.1112/s0024611597000403`.
* L. C. Grove, *Classical Groups and Geometric Algebra*, Graduate Studies in Mathematics **39**,
  American Mathematical Society, Providence, RI, 2002, `doi:10.1090/gsm/039`.
* D. E. Taylor, *The Geometry of the Classical Groups*, Sigma Series in Pure Mathematics **9**,
  Heldermann Verlag, Berlin, 1992.

## Tags

Kerdock set, skew-symmetric matrix, finite field, mutually unbiased bases, projective 2-design
-/

public section

open scoped Matrix BigOperators InnerProductSpace RealInnerProductSpace

/-! ### Private characteristic-two arithmetic helpers -/

section ZModTwoHelpers

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_mul_self (a : ZMod 2) : a * a = a := by
  fin_cases a <;> rfl

end ZModTwoHelpers

/-! ### Section 1: Kerdock sets, cardinality bound, and odd-dimension obstruction -/

namespace Matrix

section KerdockSet

variable {k : ℕ}

/-- A **Kerdock set** in dimension `k` is a finite collection `K` of `2 ^ (k - 1)` skew-symmetric
`k × k` matrices over `ZMod 2` such that `M + M'` is invertible (`IsUnit (M + M')`) for all
distinct `M, M' ∈ K`. -/
@[expose]
def IsKerdockSet (K : Finset (Matrix (Fin k) (Fin k) (ZMod 2))) : Prop :=
  K.card = 2 ^ (k - 1) ∧ (∀ M ∈ K, M.IsSkewSymmZModTwo) ∧
    (K : Set (Matrix (Fin k) (Fin k) (ZMod 2))).Pairwise fun M M' ↦ IsUnit (M + M')

/-- Definitional unfolding of `Matrix.IsKerdockSet`. -/
theorem isKerdockSet_def (K : Finset (Matrix (Fin k) (Fin k) (ZMod 2))) :
    IsKerdockSet K =
      (K.card = 2 ^ (k - 1) ∧ (∀ M ∈ K, M.IsSkewSymmZModTwo) ∧
        (K : Set (Matrix (Fin k) (Fin k) (ZMod 2))).Pairwise fun M M' ↦ IsUnit (M + M')) :=
  rfl

/-- Characterization of `Matrix.IsKerdockSet`. -/
theorem isKerdockSet_iff {K : Finset (Matrix (Fin k) (Fin k) (ZMod 2))} :
    IsKerdockSet K ↔
      K.card = 2 ^ (k - 1) ∧ (∀ M ∈ K, M.IsSkewSymmZModTwo) ∧
        (K : Set (Matrix (Fin k) (Fin k) (ZMod 2))).Pairwise fun M M' ↦ IsUnit (M + M') :=
  Iff.rfl

/-- A Kerdock set in dimension `k` has cardinality `2 ^ (k - 1)`. -/
theorem IsKerdockSet.card_eq {K : Finset (Matrix (Fin k) (Fin k) (ZMod 2))}
    (hK : IsKerdockSet K) : K.card = 2 ^ (k - 1) :=
  hK.1

/-- Every Kerdock set is nonempty. -/
theorem IsKerdockSet.nonempty {K : Finset (Matrix (Fin k) (Fin k) (ZMod 2))}
    (hK : IsKerdockSet K) : K.Nonempty :=
  Finset.card_pos.mp (hK.card_eq ▸ by positivity)

/-- Every matrix belonging to a Kerdock set is skew-symmetric over `ZMod 2`. -/
theorem IsKerdockSet.isSkewSymmZModTwo {K : Finset (Matrix (Fin k) (Fin k) (ZMod 2))}
    (hK : IsKerdockSet K) {M : Matrix (Fin k) (Fin k) (ZMod 2)} (hM : M ∈ K) :
    M.IsSkewSymmZModTwo :=
  hK.2.1 M hM

/-- Distinct matrices in a Kerdock set satisfy `Set.Pairwise` invertibility of sums. -/
theorem IsKerdockSet.pairwise_isUnit_add {K : Finset (Matrix (Fin k) (Fin k) (ZMod 2))}
    (hK : IsKerdockSet K) :
    (K : Set (Matrix (Fin k) (Fin k) (ZMod 2))).Pairwise fun M M' ↦ IsUnit (M + M') :=
  hK.2.2

/-- For any two distinct matrices `M, M'` in a Kerdock set `K`, `M + M'` is invertible. -/
theorem IsKerdockSet.isUnit_add {K : Finset (Matrix (Fin k) (Fin k) (ZMod 2))}
    (hK : IsKerdockSet K) {M M' : Matrix (Fin k) (Fin k) (ZMod 2)}
    (hM : M ∈ K) (hM' : M' ∈ K) (hne : M ≠ M') : IsUnit (M + M') :=
  hK.2.2 hM hM' hne

/-- For any two distinct matrices `M, M'` in a Kerdock set `K`, `(M + M').det ≠ 0`. -/
theorem IsKerdockSet.det_add_ne_zero {K : Finset (Matrix (Fin k) (Fin k) (ZMod 2))}
    (hK : IsKerdockSet K) {M M' : Matrix (Fin k) (Fin k) (ZMod 2)}
    (hM : M ∈ K) (hM' : M' ∈ K) (hne : M ≠ M') : (M + M').det ≠ 0 :=
  ((isUnit_iff_isUnit_det (M + M')).mp (hK.isUnit_add hM hM' hne)).ne_zero

/-- **Cardinality upper bound for pairwise invertible skew-symmetric families**: for `1 ≤ k`, any
finite set `S` of skew-symmetric `k × k` matrices over `ZMod 2` whose distinct sums `M + M'` are
invertible has cardinality at most `2 ^ (k - 1)`. -/
theorem card_le_two_pow_sub_one_of_isSkewSymmZModTwo (hk : 1 ≤ k)
    {S : Finset (Matrix (Fin k) (Fin k) (ZMod 2))}
    (hskew : ∀ M ∈ S, M.IsSkewSymmZModTwo)
    (hpair : (S : Set (Matrix (Fin k) (Fin k) (ZMod 2))).Pairwise fun M M' ↦ IsUnit (M + M')) :
    S.card ≤ 2 ^ (k - 1) := by
  -- Step 1: Project each matrix to the off-diagonal tail of row `0`.
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  let rowZeroTail : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod 2) → (Fin m → ZMod 2) :=
    fun M j ↦ M 0 j.succ
  -- Step 2: Equal row-`0` tails force `(M + M') *ᵥ e0 = 0`, contradicting invertibility.
  have hinj : Set.InjOn rowZeroTail S := by
    intro M hM M' hM' hrow
    by_contra hne
    obtain ⟨u, hu⟩ := hpair hM hM' hne
    have hsum_skew : (M + M').IsSkewSymmZModTwo := (hskew M hM).add (hskew M' hM')
    let e0 : Fin (m + 1) → ZMod 2 := Pi.single 0 1
    have hmul0 : (M + M') *ᵥ e0 = 0 := by
      ext i
      rw [Pi.zero_apply, mulVec_single_one, col_apply, hsum_skew.apply_symm 0 i]
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact hsum_skew.diag_eq_zero 0
      · have hj : M 0 j.succ = M' 0 j.succ := congrFun hrow j
        simp only [Matrix.add_apply, hj, CharTwo.add_self_eq_zero]
    have he0_zero : e0 = 0 := by
      have hinv := congrArg (u⁻¹.val *ᵥ ·) hmul0
      rw [mulVec_mulVec, ← hu] at hinv
      simpa only [Units.inv_mul, one_mulVec, mulVec_zero] using hinv
    have h10 : (1 : ZMod 2) = 0 := by
      simpa only [e0, Pi.single_eq_same, Pi.zero_apply] using congrFun he0_zero 0
    exact one_ne_zero h10
  -- Step 3: Conclude by injectivity into `Fin m → ZMod 2`.
  calc
    S.card = (S.image rowZeroTail).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Fin m → ZMod 2) := Finset.card_le_univ _
    _ = 2 ^ ((m + 1) - 1) := by simp [Fintype.card_fin, ZMod.card]

/-- No skew-symmetric `k × k` matrix over `ZMod 2` is invertible when `k` is odd. -/
theorem not_isUnit_of_isSkewSymmZModTwo_of_odd (hk : Odd k)
    {M : Matrix (Fin k) (Fin k) (ZMod 2)} (hM : M.IsSkewSymmZModTwo) :
    ¬ IsUnit M := by
  intro hu
  have halt : (Matrix.toBilin' M).IsAlt := (isSkewSymmZModTwo_iff_isAlt_toBilin' M).mp hM
  have hdet : M.det ≠ 0 := ((isUnit_iff_isUnit_det M).mp hu).ne_zero
  have hnd : (Matrix.toBilin' M).Nondegenerate :=
    LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr hdet
  have heven : Even (Module.finrank (ZMod 2) (Fin k → ZMod 2)) :=
    LinearMap.BilinForm.IsAlt.even_finrank halt hnd
  rw [Module.finrank_fin_fun] at heven
  exact (Nat.not_even_iff_odd.mpr hk) heven

/-- **Odd-dimension obstruction for Kerdock sets**: for odd `k` with `3 ≤ k`, no Kerdock set exists
in `Matrix (Fin k) (Fin k) (ZMod 2)`. -/
theorem not_isKerdockSet_of_odd (hk : Odd k) (hk3 : 3 ≤ k)
    (K : Finset (Matrix (Fin k) (Fin k) (ZMod 2))) :
    ¬ IsKerdockSet K := by
  intro hK
  have hcard : 1 < K.card := by
    rw [hK.card_eq]
    have hk1 : 2 ≤ k - 1 := by omega
    calc
      1 < 2 ^ 2 := by decide
      _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) hk1
  obtain ⟨M, hM, M', hM', hne⟩ := Finset.one_lt_card.mp hcard
  exact not_isUnit_of_isSkewSymmZModTwo_of_odd hk
    ((hK.isSkewSymmZModTwo hM).add (hK.isSkewSymmZModTwo hM'))
    (hK.isUnit_add hM hM' hne)

end KerdockSet

end Matrix

/-! ### Section 2: Kerdock mutually unbiased bases and projective `2`-designs -/

namespace InnerProductGeometry

section KerdockDesign

variable {k : ℕ}

/-- Family of `|K| + 1` orthonormal bases in `EuclideanSpace ℝ (Fin k → ZMod 2)` indexed by
`Option K`, sending `none` to the standard coordinate basis
`EuclideanSpace.basisFun (Fin k → ZMod 2) ℝ` and `some M` to the Kerdock basis `kerdockVec M.1`. -/
@[expose]
noncomputable def kerdockMUBFamily (K : Finset (Matrix (Fin k) (Fin k) (ZMod 2))) :
    Option K → (Fin k → ZMod 2) → EuclideanSpace ℝ (Fin k → ZMod 2)
  | none => ⇑(EuclideanSpace.basisFun (Fin k → ZMod 2) ℝ)
  | some M => kerdockVec M.1

/-- Definitional unfolding of `InnerProductGeometry.kerdockMUBFamily`. -/
theorem kerdockMUBFamily_def (K : Finset (Matrix (Fin k) (Fin k) (ZMod 2)))
    (b : Option K) :
    kerdockMUBFamily K b =
      match b with
      | none => ⇑(EuclideanSpace.basisFun (Fin k → ZMod 2) ℝ)
      | some M => kerdockVec M.1 :=
  rfl

@[simp, grind =]
theorem kerdockMUBFamily_none (K : Finset (Matrix (Fin k) (Fin k) (ZMod 2))) :
    kerdockMUBFamily K none = ⇑(EuclideanSpace.basisFun (Fin k → ZMod 2) ℝ) :=
  rfl

@[simp, grind =]
theorem kerdockMUBFamily_some (K : Finset (Matrix (Fin k) (Fin k) (ZMod 2))) (M : K) :
    kerdockMUBFamily K (some M) = kerdockVec M.1 :=
  rfl

/-- When every matrix in `K` is skew-symmetric over `ZMod 2` and distinct elements of `K` have
invertible sums, `kerdockMUBFamily K` is a system of mutually unbiased orthonormal bases in
`EuclideanSpace ℝ (Fin k → ZMod 2)`. -/
theorem isMutuallyUnbiasedBases_kerdockMUBFamily
    {K : Finset (Matrix (Fin k) (Fin k) (ZMod 2))}
    (hskew : ∀ M ∈ K, M.IsSkewSymmZModTwo)
    (hpair : (K : Set (Matrix (Fin k) (Fin k) (ZMod 2))).Pairwise fun M M' ↦ IsUnit (M + M')) :
    IsMutuallyUnbiasedBases (kerdockMUBFamily K) := by
  rw [isMutuallyUnbiasedBases_iff]
  refine ⟨?_, ?_⟩
  · rintro (_ | M)
    · exact (EuclideanSpace.basisFun (Fin k → ZMod 2) ℝ).orthonormal
    · exact orthonormal_kerdockVec (hskew M.1 M.2)
  · rintro (_ | M) (_ | M') hne
    · exact (hne rfl).elim
    · exact areUnbiased_euclideanBasis_kerdockVec M'.1
    · exact (areUnbiased_euclideanBasis_kerdockVec M.1).symm
    · have hMM' : M.1 ≠ M'.1 := fun h ↦ hne (congrArg some (Subtype.ext h))
      exact areUnbiased_kerdockVec_of_isUnit (hskew M.1 M.2) (hskew M'.1 M'.2)
        (hpair M.2 M'.2 hMM')

/-- Every Kerdock set `K` determines a system of `2 ^ (k - 1) + 1` mutually unbiased orthonormal
bases in `EuclideanSpace ℝ (Fin k → ZMod 2)`. -/
theorem isMutuallyUnbiasedBases_kerdockMUBFamily_of_isKerdockSet
    {K : Finset (Matrix (Fin k) (Fin k) (ZMod 2))} (hK : Matrix.IsKerdockSet K) :
    IsMutuallyUnbiasedBases (kerdockMUBFamily K) :=
  isMutuallyUnbiasedBases_kerdockMUBFamily hK.2.1 hK.pairwise_isUnit_add

/-- **Kerdock projective `2`-design theorem**: for any Kerdock set `K` in dimension `k`, the
concatenated family `Function.uncurry (kerdockMUBFamily K)` of `(2 ^ (k - 1) + 1) * 2 ^ k` unit
vectors is a projective `2`-design in `EuclideanSpace ℝ (Fin k → ZMod 2)`. -/
theorem isProjectiveDesign_two_kerdockMUBFamily
    {K : Finset (Matrix (Fin k) (Fin k) (ZMod 2))} (hK : Matrix.IsKerdockSet K) :
    IsProjectiveDesign (Function.uncurry (kerdockMUBFamily K)) 2 := by
  have hmub := isMutuallyUnbiasedBases_kerdockMUBFamily_of_isKerdockSet hK
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- Step 1: Handle the degenerate `1`-dimensional boundary case `k = 0`.
    rw [isProjectiveDesign_iff]
    refine ⟨⟨(none, 0)⟩, fun p ↦ ?_, fun m _ _ x ↦ ?_⟩
    · rw [mem_sphere_zero_iff_norm, Function.uncurry_apply_pair]
      exact (hmub.orthonormal p.1).1 p.2
    · have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 0 → ZMod 2)) = 1 := by
        simp [finrank_euclideanSpace]
      rw [hfin, projDesignConst_one_left, one_mul]
      have hterm : ∀ p : Option K × (Fin 0 → ZMod 2),
          ⟪x, Function.uncurry (kerdockMUBFamily K) p⟫_ℝ ^ (2 * m) = ‖x‖ ^ (2 * m) := fun p ↦ by
        let u := Function.uncurry (kerdockMUBFamily K) p
        have hu : ‖u‖ = 1 := (hmub.orthonormal p.1).1 p.2
        have hu_sq : (u 0) ^ 2 = 1 := by
          have h := EuclideanSpace.real_norm_sq_eq u
          rw [hu, one_pow, Fintype.sum_subsingleton _ (0 : Fin 0 → ZMod 2)] at h
          exact h.symm
        have hx_sq : ‖x‖ ^ 2 = (x 0) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_subsingleton _ (0 : Fin 0 → ZMod 2)]
        have hinner : ⟪x, u⟫_ℝ = u 0 * x 0 := by
          rw [PiLp.inner_apply, Fintype.sum_subsingleton _ (0 : Fin 0 → ZMod 2),
            RCLike.inner_apply, conj_trivial]
        calc
          ⟪x, u⟫_ℝ ^ (2 * m) = ((u 0 * x 0) ^ 2) ^ m := by rw [hinner, pow_mul]
          _ = ((u 0) ^ 2 * (x 0) ^ 2) ^ m := by rw [mul_pow]
          _ = (‖x‖ ^ 2) ^ m := by rw [hu_sq, one_mul, hx_sq]
          _ = ‖x‖ ^ (2 * m) := (pow_mul ‖x‖ 2 m).symm
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard : (Fintype.card (Option K × (Fin 0 → ZMod 2)) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero _ _ ⟨(none, 0)⟩)
      exact mul_div_cancel_left₀ _ hcard
  · -- Step 2: For `k ≥ 1`, deduce the projective `2`-design from `d / 2 + 1` MUBs.
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      simp [pow_succ']
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin k → ZMod 2)) = 2 ^ k := by
      simp [finrank_euclideanSpace, Fintype.card_fin, ZMod.card]
    have heven : Even (Module.finrank ℝ (EuclideanSpace ℝ (Fin k → ZMod 2))) := by
      rw [hfin, hpow]
      exact even_two_mul _
    have hcard_ι : Fintype.card (Fin k → ZMod 2) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin k → ZMod 2)) := by
      rw [hfin]
      simp [Fintype.card_fin, ZMod.card]
    have hcard_β : Fintype.card (Option K) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin k → ZMod 2)) / 2 + 1 := by
      rw [Fintype.card_option, Fintype.card_coe, hK.card_eq, hfin, hpow,
        Nat.mul_div_right _ (by decide)]
    exact hmub.isProjectiveDesign_two heven hcard_ι hcard_β

end KerdockDesign

end InnerProductGeometry

/-! ### Section 3: Calderbank–Cameron–Kantor–Seidel (CCKS) construction -/

namespace Matrix

section CCKS

/-- **Frobenius invariance of the finite-field trace over `ZMod 2`**: for any finite field `L` over
`ZMod 2` and any `z : L`, `Algebra.trace (ZMod 2) L (z ^ 2) = Algebra.trace (ZMod 2) L z`. -/
theorem trace_sq_eq_trace {L : Type*} [Field L] [Finite L] [Algebra (ZMod 2) L] (z : L) :
    Algebra.trace (ZMod 2) L (z ^ 2) = Algebra.trace (ZMod 2) L z := by
  have : CharP L 2 := by
    rw [← Algebra.charP_iff (ZMod 2) L 2]
    exact ZMod.charP 2
  apply (algebraMap (ZMod 2) L).injective
  have htr_sq :
      (algebraMap (ZMod 2) L (Algebra.trace (ZMod 2) L z)) ^ 2 =
        algebraMap (ZMod 2) L (Algebra.trace (ZMod 2) L z) := by
    rw [← map_pow, show Algebra.trace (ZMod 2) L z ^ 2 = Algebra.trace (ZMod 2) L z from
      FiniteField.pow_card _]
  rw [← htr_sq, FiniteField.algebraMap_trace_eq_sum_pow (ZMod 2) L (z ^ 2),
    FiniteField.algebraMap_trace_eq_sum_pow (ZMod 2) L z]
  change _ = frobenius L 2 _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (z ^ 2) ^ (Nat.card (ZMod 2) ^ i) = (z ^ (Nat.card (ZMod 2) ^ i)) ^ 2
  rw [← pow_mul, ← pow_mul, mul_comm]

/-- When `k` is even and `2 ≤ k`, `GaloisField 2 (k - 1)` has odd degree `k - 1` over `ZMod 2`, so
`Algebra.trace (ZMod 2) (GaloisField 2 (k - 1)) 1 = 1`. -/
theorem trace_one_galoisField_two {k : ℕ} (hk : Even k) (hk2 : 2 ≤ k) :
    Algebra.trace (ZMod 2) (GaloisField 2 (k - 1)) 1 = 1 := by
  have hk1 : k - 1 ≠ 0 := by omega
  have htr := Algebra.trace_algebraMap (R := ZMod 2) (S := GaloisField 2 (k - 1)) (1 : ZMod 2)
  rw [map_one, GaloisField.finrank 2 hk1, nsmul_one] at htr
  rw [htr]
  obtain ⟨m, rfl⟩ := hk
  have hm1 : 1 ≤ m := by omega
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hm1
  have hsub : q + 1 + (q + 1) - 1 = 2 * q + 1 := by omega
  rw [hsub]
  push_cast
  simp [show (2 : ZMod 2) = 0 by decide]

/-- Dimension of the CCKS ambient vector space `GaloisField 2 (k - 1) × ZMod 2` over `ZMod 2`
equals `k` for `2 ≤ k`. -/
theorem finrank_ccksSpace {k : ℕ} (hk2 : 2 ≤ k) :
    Module.finrank (ZMod 2) (GaloisField 2 (k - 1) × ZMod 2) = k := by
  have hk1 : k - 1 ≠ 0 := by omega
  rw [Module.finrank_prod, GaloisField.finrank 2 hk1, Module.finrank_self]
  omega

/-- **CCKS bilinear pairing** on `GaloisField 2 (k - 1) × ZMod 2` over `ZMod 2`, given by
`(x, α) ⬝ (y, β) = Algebra.trace (ZMod 2) _ (x * y) + α * β`. -/
@[expose]
noncomputable def ccksPairing (k : ℕ) :
    LinearMap.BilinForm (ZMod 2) (GaloisField 2 (k - 1) × ZMod 2) :=
  LinearMap.mk₂ (ZMod 2)
    (fun u v ↦ Algebra.trace (ZMod 2) (GaloisField 2 (k - 1)) (u.1 * v.1) + u.2 * v.2)
    (fun u₁ u₂ v ↦ by
      simp only [Prod.fst_add, Prod.snd_add, add_mul, map_add]
      ring)
    (fun c u v ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_mul_assoc, LinearMap.map_smul, smul_eq_mul]
      ring)
    (fun u v₁ v₂ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, mul_add, map_add]
      ring)
    (fun c u v ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, mul_smul_comm, LinearMap.map_smul, smul_eq_mul]
      ring)

/-- Definitional unfolding of `Matrix.ccksPairing`. -/
theorem ccksPairing_def (k : ℕ) (u v : GaloisField 2 (k - 1) × ZMod 2) :
    ccksPairing k u v =
      Algebra.trace (ZMod 2) (GaloisField 2 (k - 1)) (u.1 * v.1) + u.2 * v.2 :=
  rfl

/-- Evaluation of `Matrix.ccksPairing`. -/
@[simp, grind =]
theorem ccksPairing_apply (k : ℕ) (u v : GaloisField 2 (k - 1) × ZMod 2) :
    ccksPairing k u v =
      Algebra.trace (ZMod 2) (GaloisField 2 (k - 1)) (u.1 * v.1) + u.2 * v.2 :=
  rfl

/-- `Matrix.ccksPairing k` is symmetric. -/
theorem isSymm_ccksPairing (k : ℕ) : (ccksPairing k).IsSymm :=
  ⟨fun u v ↦ by simp only [ccksPairing_apply, mul_comm u.1 v.1, mul_comm u.2 v.2]⟩

/-- `Matrix.ccksPairing k` is nondegenerate over `ZMod 2` (via nondegeneracy of the finite-field
trace form to `ZMod 2`). -/
theorem nondegenerate_ccksPairing (k : ℕ) : (ccksPairing k).Nondegenerate := by
  have hleft : (ccksPairing k).SeparatingLeft := fun u hu ↦ by
    have hu2 : u.2 = 0 := by
      simpa only [ccksPairing_apply, mul_zero, map_zero, zero_add, mul_one] using hu (0, 1)
    have hu1 : u.1 = 0 :=
      (traceForm_nondegenerate (ZMod 2) (GaloisField 2 (k - 1))).1 u.1 fun b ↦ by
        rw [Algebra.traceForm_apply]
        have hb := hu (b, 0)
        simp only [ccksPairing_apply, mul_zero, add_zero] at hb
        exact hb
    exact Prod.ext hu1 hu2
  refine ⟨hleft, fun v hv ↦ hleft v fun w ↦ ?_⟩
  rw [(isSymm_ccksPairing k).eq v w]
  exact hv w

/-- **CCKS linear operator** `L_s` on `GaloisField 2 (k - 1) × ZMod 2` over `ZMod 2`, sending
`(x, α)` to `(s ^ 2 * x + tr(s * x) • s + α • s, tr(s * x))`. -/
@[expose]
noncomputable def ccksMap {k : ℕ} (s : GaloisField 2 (k - 1)) :
    (GaloisField 2 (k - 1) × ZMod 2) →ₗ[ZMod 2] (GaloisField 2 (k - 1) × ZMod 2) where
  toFun v :=
    (s ^ 2 * v.1 + Algebra.trace (ZMod 2) (GaloisField 2 (k - 1)) (s * v.1) • s + v.2 • s,
      Algebra.trace (ZMod 2) (GaloisField 2 (k - 1)) (s * v.1))
  map_add' u v := by
    ext
    · simp only [Prod.fst_add, Prod.snd_add, mul_add, map_add, add_smul]
      abel
    · simp [mul_add]
  map_smul' c v := by
    ext
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, mul_smul_comm,
        LinearMap.map_smul, smul_add, mul_smul]
    · simp

/-- Definitional unfolding of `Matrix.ccksMap`. -/
theorem ccksMap_def {k : ℕ} (s : GaloisField 2 (k - 1))
    (v : GaloisField 2 (k - 1) × ZMod 2) :
    ccksMap s v =
      (s ^ 2 * v.1 + Algebra.trace (ZMod 2) (GaloisField 2 (k - 1)) (s * v.1) • s + v.2 • s,
        Algebra.trace (ZMod 2) (GaloisField 2 (k - 1)) (s * v.1)) :=
  rfl

/-- Pointwise evaluation of `Matrix.ccksMap`. -/
@[simp, grind =]
theorem ccksMap_apply {k : ℕ} (s : GaloisField 2 (k - 1))
    (v : GaloisField 2 (k - 1) × ZMod 2) :
    ccksMap s v =
      (s ^ 2 * v.1 + Algebra.trace (ZMod 2) (GaloisField 2 (k - 1)) (s * v.1) • s + v.2 • s,
        Algebra.trace (ZMod 2) (GaloisField 2 (k - 1)) (s * v.1)) :=
  rfl

/-- At `s = 0`, `ccksMap 0` is the zero linear map. -/
@[simp]
theorem ccksMap_zero {k : ℕ} : ccksMap (0 : GaloisField 2 (k - 1)) = 0 := by
  ext v <;> simp

/-- **CCKS isotropy**: `ccksPairing k v (ccksMap s v) = 0` for all `s` and `v`. -/
theorem ccksPairing_self_ccksMap {k : ℕ} (s : GaloisField 2 (k - 1))
    (v : GaloisField 2 (k - 1) × ZMod 2) :
    ccksPairing k v (ccksMap s v) = 0 := by
  rcases v with ⟨x, α⟩
  simp only [ccksPairing_apply, ccksMap_apply]
  have hmul :
      x * (s ^ 2 * x + Algebra.trace (ZMod 2) (GaloisField 2 (k - 1)) (s * x) • s + α • s) =
        (s * x) ^ 2 + Algebra.trace (ZMod 2) (GaloisField 2 (k - 1)) (s * x) • (s * x) +
          α • (s * x) := by
    simp only [Algebra.smul_def]
    ring
  rw [hmul, map_add, map_add, LinearMap.map_smul, LinearMap.map_smul, trace_sq_eq_trace,
    smul_eq_mul, smul_eq_mul]
  set t := Algebra.trace (ZMod 2) (GaloisField 2 (k - 1)) (s * x)
  calc
    t + t * t + α * t + α * t = (t + t) + (α * t + α * t) := by rw [zmod2_mul_self t]; ring
    _ = 0 := by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]

/-- **CCKS self-adjointness**: `ccksPairing k u (ccksMap s v) = ccksPairing k (ccksMap s u) v`
for all `s`, `u`, `v`. -/
theorem ccksPairing_ccksMap_symm {k : ℕ} (s : GaloisField 2 (k - 1))
    (u v : GaloisField 2 (k - 1) × ZMod 2) :
    ccksPairing k u (ccksMap s v) = ccksPairing k (ccksMap s u) v := by
  rcases u with ⟨x, α⟩
  rcases v with ⟨y, β⟩
  simp only [ccksPairing_apply, ccksMap_apply]
  have hlhs :
      x * (s ^ 2 * y + Algebra.trace (ZMod 2) (GaloisField 2 (k - 1)) (s * y) • s + β • s) =
        s ^ 2 * x * y + Algebra.trace (ZMod 2) (GaloisField 2 (k - 1)) (s * y) • (s * x) +
          β • (s * x) := by
    simp only [Algebra.smul_def]
    ring
  have hrhs :
      (s ^ 2 * x + Algebra.trace (ZMod 2) (GaloisField 2 (k - 1)) (s * x) • s + α • s) * y =
        s ^ 2 * x * y + Algebra.trace (ZMod 2) (GaloisField 2 (k - 1)) (s * x) • (s * y) +
          α • (s * y) := by
    simp only [Algebra.smul_def]
    ring
  rw [hlhs, hrhs, map_add, map_add, map_add, map_add, LinearMap.map_smul, LinearMap.map_smul,
    LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- **CCKS kernel triviality**: when `k` is even and `2 ≤ k`, `ccksMap r - ccksMap s` has trivial
kernel for all distinct `r, s : GaloisField 2 (k - 1)`. -/
theorem ker_ccksMap_sub_eq_bot {k : ℕ} (hk : Even k) (hk2 : 2 ≤ k)
    {r s : GaloisField 2 (k - 1)} (hrs : r ≠ s) :
    LinearMap.ker (ccksMap r - ccksMap s) = ⊥ := by
  -- Step 1: Extract the trace and first-coordinate equations on `(x, α) ∈ ker (ccksMap r - ...)`.
  rw [Submodule.eq_bot_iff]
  rintro ⟨x, α⟩ hker
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hker
  have htr_eq :
      Algebra.trace (ZMod 2) (GaloisField 2 (k - 1)) (r * x) =
        Algebra.trace (ZMod 2) (GaloisField 2 (k - 1)) (s * x) :=
    congrArg Prod.snd hker
  set t := Algebra.trace (ZMod 2) (GaloisField 2 (k - 1)) (r * x)
  have htr_sum : Algebra.trace (ZMod 2) (GaloisField 2 (k - 1)) ((r + s) * x) = 0 := by
    rw [add_mul, map_add, ← htr_eq]
    exact CharTwo.add_self_eq_zero t
  have hfst :
      r ^ 2 * x + t • r + α • r = s ^ 2 * x + t • s + α • s := by
    simpa only [ccksMap_apply, ← htr_eq] using congrArg Prod.fst hker
  -- Step 2: Factor `(r + s)` from the first-coordinate difference in characteristic `2`.
  have hrs_ne : r + s ≠ 0 := fun h0 ↦ hrs <| by
    calc r = r + (s + s) := by rw [CharTwo.add_self_eq_zero, add_zero]
      _ = (r + s) + s := (add_assoc r s s).symm
      _ = s := by rw [h0, zero_add]
  have hprod :
      (r + s) * ((r + s) * x + algebraMap (ZMod 2) (GaloisField 2 (k - 1)) (t + α)) = 0 := by
    have hdiff : (r ^ 2 * x + t • r + α • r) + (s ^ 2 * x + t • s + α • s) = 0 := by
      rw [hfst, CharTwo.add_self_eq_zero]
    calc
      (r + s) * ((r + s) * x + algebraMap (ZMod 2) (GaloisField 2 (k - 1)) (t + α))
        = (r + s) ^ 2 * x + (algebraMap (ZMod 2) (GaloisField 2 (k - 1)) t +
            algebraMap (ZMod 2) (GaloisField 2 (k - 1)) α) * (r + s) := by rw [map_add]; ring
      _ = (r ^ 2 * x + t • r + α • r) + (s ^ 2 * x + t • s + α • s) := by
          rw [CharTwo.add_sq]; simp only [Algebra.smul_def]; ring
      _ = 0 := hdiff
  have hlin : (r + s) * x + algebraMap (ZMod 2) (GaloisField 2 (k - 1)) (t + α) = 0 :=
    (mul_eq_zero.mp hprod).resolve_left hrs_ne
  -- Step 3: Apply `Algebra.trace` with `tr(1) = 1` to force `t + α = 0`, then `x = 0` and `α = 0`.
  have hta : t + α = 0 := by
    have htr0 := congrArg (Algebra.trace (ZMod 2) (GaloisField 2 (k - 1))) hlin
    rw [map_add, htr_sum, zero_add, map_zero, Algebra.algebraMap_eq_smul_one, LinearMap.map_smul,
      trace_one_galoisField_two hk hk2, smul_eq_mul, mul_one] at htr0
    exact htr0
  have hx0 : x = 0 := by
    rw [hta, map_zero, add_zero] at hlin
    exact (mul_eq_zero.mp hlin).resolve_left hrs_ne
  have ht0 : t = 0 := by simp [t, hx0]
  have hα0 : α = 0 := by rwa [ht0, zero_add] at hta
  exact Prod.ext hx0 hα0

/-- The parametrization `s ↦ ccksMap s` is injective for every `k : ℕ`. -/
theorem injective_ccksMap (k : ℕ) :
    Function.Injective (ccksMap (k := k)) := by
  intro r s hrs
  have htr : ∀ x : GaloisField 2 (k - 1),
      Algebra.trace (ZMod 2) (GaloisField 2 (k - 1)) ((r - s) * x) = 0 := fun x ↦ by
    have h := congrArg Prod.snd (LinearMap.congr_fun hrs (x, 0))
    simp only [ccksMap_apply] at h
    rw [sub_mul, map_sub, h, sub_self]
  exact sub_eq_zero.mp ((traceForm_nondegenerate (ZMod 2) (GaloisField 2 (k - 1))).1 (r - s) htr)

/-- **CCKS matrix** `M_s` with respect to an `𝔽₂`-basis `B` of
`GaloisField 2 (k - 1) × ZMod 2`, with entries `(B i) ⬝ (ccksMap s (B j))`. -/
@[expose]
noncomputable def ccksMatrix {k : ℕ} {ι : Type*}
    (B : Module.Basis ι (ZMod 2) (GaloisField 2 (k - 1) × ZMod 2))
    (s : GaloisField 2 (k - 1)) : Matrix ι ι (ZMod 2) :=
  Matrix.of fun i j ↦ ccksPairing k (B i) (ccksMap s (B j))

/-- Definitional unfolding of `Matrix.ccksMatrix`. -/
theorem ccksMatrix_def {k : ℕ} {ι : Type*}
    (B : Module.Basis ι (ZMod 2) (GaloisField 2 (k - 1) × ZMod 2))
    (s : GaloisField 2 (k - 1)) :
    ccksMatrix B s = Matrix.of fun i j ↦ ccksPairing k (B i) (ccksMap s (B j)) :=
  rfl

/-- Entrywise evaluation of `Matrix.ccksMatrix`. -/
@[simp, grind =]
theorem ccksMatrix_apply {k : ℕ} {ι : Type*}
    (B : Module.Basis ι (ZMod 2) (GaloisField 2 (k - 1) × ZMod 2))
    (s : GaloisField 2 (k - 1)) (i j : ι) :
    ccksMatrix B s i j = ccksPairing k (B i) (ccksMap s (B j)) :=
  rfl

/-- At `s = 0`, `ccksMatrix B 0 = 0`. -/
@[simp]
theorem ccksMatrix_zero {k : ℕ} {ι : Type*}
    (B : Module.Basis ι (ZMod 2) (GaloisField 2 (k - 1) × ZMod 2)) :
    ccksMatrix B 0 = 0 := by
  ext i j
  simp

/-- Factorization of `ccksMatrix B s` as the Gram matrix of `ccksPairing k` multiplied by the
matrix of `ccksMap s` in basis `B`. -/
theorem ccksMatrix_eq_toMatrix_mul {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Module.Basis ι (ZMod 2) (GaloisField 2 (k - 1) × ZMod 2))
    (s : GaloisField 2 (k - 1)) :
    ccksMatrix B s =
      LinearMap.BilinForm.toMatrix B (ccksPairing k) * LinearMap.toMatrix B B (ccksMap s) := by
  rw [← LinearMap.BilinForm.toMatrix_compRight]
  ext i j
  simp

/-- Every `ccksMatrix B s` indexed by `Fin k` is skew-symmetric over `ZMod 2`. -/
theorem isSkewSymmZModTwo_ccksMatrix {k : ℕ}
    (B : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 (k - 1) × ZMod 2))
    (s : GaloisField 2 (k - 1)) :
    (ccksMatrix B s).IsSkewSymmZModTwo := by
  rw [isSkewSymmZModTwo_iff]
  refine ⟨?_, fun i ↦ ccksPairing_self_ccksMap s (B i)⟩
  ext i j
  simp only [transpose_apply, ccksMatrix_apply]
  rw [(isSymm_ccksPairing k).eq (B j) (ccksMap s (B i)), ccksPairing_ccksMap_symm]

/-- The matrix parametrization `s ↦ ccksMatrix B s` is injective for any `𝔽₂`-basis `B` of
`GaloisField 2 (k - 1) × ZMod 2`. -/
theorem injective_ccksMatrix {k : ℕ} {ι : Type*}
    (B : Module.Basis ι (ZMod 2) (GaloisField 2 (k - 1) × ZMod 2)) :
    Function.Injective (ccksMatrix B) := by
  intro r s hrs
  apply injective_ccksMap k
  refine B.ext fun j ↦ ?_
  have hzero : (ccksPairing k).flip (ccksMap r (B j) - ccksMap s (B j)) = 0 :=
    B.ext fun i ↦ by
      have hij : ccksMatrix B r i j = ccksMatrix B s i j := congrFun (congrFun hrs i) j
      simp only [ccksMatrix_apply] at hij
      change ccksPairing k (B i) (ccksMap r (B j) - ccksMap s (B j)) = 0
      rw [map_sub, hij, sub_self]
  exact sub_eq_zero.mp <|
    (nondegenerate_ccksPairing k).2 _ fun u ↦
      LinearMap.congr_fun hzero u

/-- When `k` is even and `2 ≤ k`, `ccksMatrix B r + ccksMatrix B s` is invertible for all distinct
`r, s : GaloisField 2 (k - 1)`. -/
theorem isUnit_ccksMatrix_add {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hk : Even k) (hk2 : 2 ≤ k)
    (B : Module.Basis ι (ZMod 2) (GaloisField 2 (k - 1) × ZMod 2))
    {r s : GaloisField 2 (k - 1)} (hrs : r ≠ s) :
    IsUnit (ccksMatrix B r + ccksMatrix B s) := by
  -- Step 1: Factor `ccksMatrix B r + ccksMatrix B s = G * toMatrix B B (ccksMap r - ccksMap s)`.
  let G := LinearMap.BilinForm.toMatrix B (ccksPairing k)
  let f := ccksMap r - ccksMap s
  have hsum : ccksMatrix B r + ccksMatrix B s = G * LinearMap.toMatrix B B f := by
    have hadd_sub : ccksMatrix B r + ccksMatrix B s = ccksMatrix B r - ccksMatrix B s := by
      ext i j
      simp [CharTwo.sub_eq_add]
    rw [hadd_sub, ccksMatrix_eq_toMatrix_mul, ccksMatrix_eq_toMatrix_mul, ← mul_sub,
      ← map_sub (LinearMap.toMatrix B B)]
  -- Step 2: Both `G` (via nondegenerate pairing) and `toMatrix B B f` (via `ker f = ⊥`) are units.
  have hG : IsUnit G := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero B).mp (nondegenerate_ccksPairing k)
  have hbij : Function.Bijective f :=
    Finite.injective_iff_bijective.mp
      (LinearMap.ker_eq_bot.mp (ker_ccksMap_sub_eq_bot hk hk2 hrs))
  let e := LinearEquiv.ofBijective f hbij
  have hmul1 :
      LinearMap.toMatrix B B f * LinearMap.toMatrix B B e.symm.toLinearMap = 1 := by
    rw [← LinearMap.toMatrix_comp]
    have hid : f ∘ₗ e.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun v ↦ e.apply_symm_apply v
    rw [hid, LinearMap.toMatrix_id]
  have hmul2 :
      LinearMap.toMatrix B B e.symm.toLinearMap * LinearMap.toMatrix B B f = 1 := by
    rw [← LinearMap.toMatrix_comp]
    have hid : e.symm.toLinearMap ∘ₗ f = LinearMap.id :=
      LinearMap.ext fun v ↦ e.symm_apply_apply v
    rw [hid, LinearMap.toMatrix_id]
  have hf : IsUnit (LinearMap.toMatrix B B f) :=
    ⟨⟨LinearMap.toMatrix B B f, LinearMap.toMatrix B B e.symm.toLinearMap, hmul1, hmul2⟩, rfl⟩
  rw [hsum]
  exact hG.mul hf

/-- **CCKS Kerdock set** `{ccksMatrix B s | s ∈ 𝔽_{2^(k-1)}}` associated to an `𝔽₂`-basis `B`
of `GaloisField 2 (k - 1) × ZMod 2` indexed by `Fin k`. -/
@[expose]
noncomputable def ccksKerdockSet {k : ℕ}
    (B : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 (k - 1) × ZMod 2)) :
    Finset (Matrix (Fin k) (Fin k) (ZMod 2)) :=
  (Set.finite_range (ccksMatrix B)).toFinset

/-- Definitional unfolding of `Matrix.ccksKerdockSet`. -/
theorem ccksKerdockSet_def {k : ℕ}
    (B : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 (k - 1) × ZMod 2)) :
    ccksKerdockSet B = (Set.finite_range (ccksMatrix B)).toFinset :=
  rfl

/-- Membership characterization for `Matrix.ccksKerdockSet`. -/
@[simp, grind =]
theorem mem_ccksKerdockSet_iff {k : ℕ}
    {B : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 (k - 1) × ZMod 2)}
    {M : Matrix (Fin k) (Fin k) (ZMod 2)} :
    M ∈ ccksKerdockSet B ↔ ∃ s : GaloisField 2 (k - 1), ccksMatrix B s = M := by
  simp [ccksKerdockSet_def]

/-- Expression of `ccksKerdockSet B` as `Finset.univ.image (ccksMatrix B)` for any `Fintype`
structure on `GaloisField 2 (k - 1)`. -/
theorem ccksKerdockSet_eq_image_univ {k : ℕ}
    (B : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 (k - 1) × ZMod 2))
    [Fintype (GaloisField 2 (k - 1))] :
    ccksKerdockSet B = Finset.univ.image (ccksMatrix B) := by
  ext M
  simp

/-- The zero matrix belongs to `ccksKerdockSet B`. -/
theorem zero_mem_ccksKerdockSet {k : ℕ}
    (B : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 (k - 1) × ZMod 2)) :
    0 ∈ ccksKerdockSet B :=
  mem_ccksKerdockSet_iff.mpr ⟨0, ccksMatrix_zero B⟩

private lemma two_le_of_ccksBasis {k : ℕ}
    (B : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 (k - 1) × ZMod 2)) : 2 ≤ k := by
  have hfin := Module.finrank_eq_card_basis B
  rw [Fintype.card_fin, Module.finrank_prod, Module.finrank_self] at hfin
  have hpos : 0 < Module.finrank (ZMod 2) (GaloisField 2 (k - 1)) := Module.finrank_pos
  omega

/-- Cardinality of `ccksKerdockSet B` equals `2 ^ (k - 1)`. -/
theorem card_ccksKerdockSet {k : ℕ}
    (B : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 (k - 1) × ZMod 2)) :
    (ccksKerdockSet B).card = 2 ^ (k - 1) := by
  have hk2 : 2 ≤ k := two_le_of_ccksBasis B
  have hk1 : k - 1 ≠ 0 := by omega
  let _ : Fintype (GaloisField 2 (k - 1)) := Fintype.ofFinite (GaloisField 2 (k - 1))
  rw [ccksKerdockSet_eq_image_univ B,
    Finset.card_image_of_injective _ (injective_ccksMatrix B), Finset.card_univ,
    ← Nat.card_eq_fintype_card, GaloisField.card 2 (k - 1) hk1]

/-- **Calderbank–Cameron–Kantor–Seidel Kerdock theorem**: for any even `k` and any `𝔽₂`-basis `B`
of `GaloisField 2 (k - 1) × ZMod 2` indexed by `Fin k`, `ccksKerdockSet B` is a Kerdock set. -/
theorem isKerdockSet_ccksKerdockSet {k : ℕ} (hk : Even k)
    (B : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 (k - 1) × ZMod 2)) :
    IsKerdockSet (ccksKerdockSet B) := by
  have hk2 : 2 ≤ k := two_le_of_ccksBasis B
  refine ⟨card_ccksKerdockSet B, ?_, ?_⟩
  · intro M hM
    obtain ⟨s, rfl⟩ := mem_ccksKerdockSet_iff.mp hM
    exact isSkewSymmZModTwo_ccksMatrix B s
  · intro M hM M' hM' hne
    obtain ⟨r, rfl⟩ := mem_ccksKerdockSet_iff.mp hM
    obtain ⟨s, rfl⟩ := mem_ccksKerdockSet_iff.mp hM'
    exact isUnit_ccksMatrix_add hk hk2 B fun hrs ↦ hne (congrArg (ccksMatrix B) hrs)

/-- Canonical `Fin k`-indexed `𝔽₂`-basis of `GaloisField 2 (k - 1) × ZMod 2` for `2 ≤ k`,
obtained by reindexing `Module.finBasis` along `finCongr (finrank_ccksSpace hk2)`. -/
@[expose]
noncomputable def ccksBasis (k : ℕ) (hk2 : 2 ≤ k) :
    Module.Basis (Fin k) (ZMod 2) (GaloisField 2 (k - 1) × ZMod 2) :=
  (Module.finBasis (ZMod 2) (GaloisField 2 (k - 1) × ZMod 2)).reindex
    (finCongr (finrank_ccksSpace hk2))

/-- Definitional unfolding of `Matrix.ccksBasis`. -/
theorem ccksBasis_def (k : ℕ) (hk2 : 2 ≤ k) :
    ccksBasis k hk2 =
      (Module.finBasis (ZMod 2) (GaloisField 2 (k - 1) × ZMod 2)).reindex
        (finCongr (finrank_ccksSpace hk2)) :=
  rfl

/-- **Standard CCKS Kerdock set** in dimension `k` (`2 ≤ k`), formed from the canonical basis
`Matrix.ccksBasis k hk2`. -/
@[expose]
noncomputable def standardKerdockSet (k : ℕ) (hk2 : 2 ≤ k) :
    Finset (Matrix (Fin k) (Fin k) (ZMod 2)) :=
  ccksKerdockSet (ccksBasis k hk2)

/-- Definitional unfolding of `Matrix.standardKerdockSet`. -/
theorem standardKerdockSet_def (k : ℕ) (hk2 : 2 ≤ k) :
    standardKerdockSet k hk2 = ccksKerdockSet (ccksBasis k hk2) :=
  rfl

/-- Cardinality of `standardKerdockSet k hk2` equals `2 ^ (k - 1)`. -/
@[simp, grind =]
theorem card_standardKerdockSet (k : ℕ) (hk2 : 2 ≤ k) :
    (standardKerdockSet k hk2).card = 2 ^ (k - 1) :=
  card_ccksKerdockSet (ccksBasis k hk2)

/-- **Existence of Kerdock sets in every even dimension `2 ≤ k`**: `standardKerdockSet k hk2` is a
Kerdock set whenever `k` is even and `2 ≤ k`. -/
theorem isKerdockSet_standardKerdockSet {k : ℕ} (hk : Even k) (hk2 : 2 ≤ k) :
    IsKerdockSet (standardKerdockSet k hk2) :=
  isKerdockSet_ccksKerdockSet hk (ccksBasis k hk2)

end CCKS

end Matrix

namespace InnerProductGeometry

section StandardKerdockDesign

/-- For every even `k` with `2 ≤ k`, `kerdockMUBFamily (Matrix.standardKerdockSet k hk2)` is a
maximal system of `2 ^ (k - 1) + 1` real mutually unbiased orthonormal bases in
`EuclideanSpace ℝ (Fin k → ZMod 2)`. -/
theorem isMutuallyUnbiasedBases_standardKerdockSet {k : ℕ} (hk : Even k) (hk2 : 2 ≤ k) :
    IsMutuallyUnbiasedBases (kerdockMUBFamily (Matrix.standardKerdockSet k hk2)) :=
  isMutuallyUnbiasedBases_kerdockMUBFamily_of_isKerdockSet
    (Matrix.isKerdockSet_standardKerdockSet hk hk2)

/-- For every even `k` with `2 ≤ k`, `Function.uncurry (kerdockMUBFamily
(Matrix.standardKerdockSet k hk2))` is a projective `2`-design in
`EuclideanSpace ℝ (Fin k → ZMod 2)`. -/
theorem isProjectiveDesign_two_standardKerdockSet {k : ℕ} (hk : Even k) (hk2 : 2 ≤ k) :
    IsProjectiveDesign
      (Function.uncurry (kerdockMUBFamily (Matrix.standardKerdockSet k hk2))) 2 :=
  isProjectiveDesign_two_kerdockMUBFamily (Matrix.isKerdockSet_standardKerdockSet hk hk2)

end StandardKerdockDesign

end InnerProductGeometry

/-! ### Section 4: Concrete examples and nonexistence at `k = 2` and `k = 3` -/

namespace Matrix

section Witnesses

/-- Explicit `2`-element Kerdock set `{0, skewSwapZModTwo}` in `Matrix (Fin 2) (Fin 2) (ZMod 2)`.
-/
@[expose]
def kerdockSetFinTwo : Finset (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
  {0, skewSwapZModTwo}

/-- Definitional unfolding of `Matrix.kerdockSetFinTwo`. -/
theorem kerdockSetFinTwo_def :
    kerdockSetFinTwo = ({0, skewSwapZModTwo} : Finset (Matrix (Fin 2) (Fin 2) (ZMod 2))) :=
  rfl

@[simp, grind =]
theorem mem_kerdockSetFinTwo_iff {M : Matrix (Fin 2) (Fin 2) (ZMod 2)} :
    M ∈ kerdockSetFinTwo ↔ M = 0 ∨ M = skewSwapZModTwo := by
  simp [kerdockSetFinTwo_def]

@[simp, grind =]
theorem card_kerdockSetFinTwo : kerdockSetFinTwo.card = 2 := by
  rw [kerdockSetFinTwo_def, Finset.card_pair skewSwapZModTwo_ne_zero.symm]

/-- `{0, skewSwapZModTwo}` is a Kerdock set at `k = 2`. -/
theorem isKerdockSet_kerdockSetFinTwo : IsKerdockSet kerdockSetFinTwo := by
  refine ⟨card_kerdockSetFinTwo, ?_, ?_⟩
  · intro M hM
    rcases mem_kerdockSetFinTwo_iff.mp hM with rfl | rfl
    · exact isSkewSymmZModTwo_zero
    · exact isSkewSymmZModTwo_skewSwapZModTwo
  · intro M hM M' hM' hne
    rcases mem_kerdockSetFinTwo_iff.mp hM with rfl | rfl <;>
      rcases mem_kerdockSetFinTwo_iff.mp hM' with rfl | rfl
    · exact (hne rfl).elim
    · simpa only [zero_add] using isUnit_skewSwapZModTwo
    · simpa only [add_zero] using isUnit_skewSwapZModTwo
    · exact (hne rfl).elim

/-- Every `2 × 2` skew-symmetric matrix over `ZMod 2` equals `0` or `skewSwapZModTwo`. -/
theorem eq_zero_or_eq_skewSwapZModTwo {M : Matrix (Fin 2) (Fin 2) (ZMod 2)}
    (hM : M.IsSkewSymmZModTwo) : M = 0 ∨ M = skewSwapZModTwo := by
  have h00 : M 0 0 = 0 := hM.diag_eq_zero 0
  have h11 : M 1 1 = 0 := hM.diag_eq_zero 1
  have h10 : M 1 0 = M 0 1 := hM.apply_symm 0 1
  rcases zmod2_eq_zero_or_one (M 0 1) with h01 | h01
  · left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h11, h10, h01]
  · right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h11, h10, h01]

/-- Uniqueness at `k = 2`: `kerdockSetFinTwo` is the unique Kerdock set in
`Matrix (Fin 2) (Fin 2) (ZMod 2)`. -/
theorem eq_kerdockSetFinTwo_of_isKerdockSet
    {K : Finset (Matrix (Fin 2) (Fin 2) (ZMod 2))} (hK : IsKerdockSet K) :
    K = kerdockSetFinTwo := by
  refine Finset.eq_of_subset_of_card_le (fun M hM ↦ ?_) ?_
  · exact mem_kerdockSetFinTwo_iff.mpr (eq_zero_or_eq_skewSwapZModTwo (hK.isSkewSymmZModTwo hM))
  · rw [card_kerdockSetFinTwo, hK.card_eq]
    decide

/-- At `k = 2`, the Galois-field CCKS construction `standardKerdockSet 2 _` coincides with
`{0, skewSwapZModTwo}`. -/
theorem standardKerdockSet_two_eq :
    standardKerdockSet 2 (by decide) = kerdockSetFinTwo :=
  eq_kerdockSetFinTwo_of_isKerdockSet (isKerdockSet_standardKerdockSet ⟨1, rfl⟩ (by decide))

/-- `standardKerdockSet 2 (by decide)` is a Kerdock set of cardinality `2`. -/
theorem isKerdockSet_standardKerdockSet_two :
    IsKerdockSet (standardKerdockSet 2 (by decide)) ∧
      (standardKerdockSet 2 (by decide)).card = 2 :=
  ⟨isKerdockSet_standardKerdockSet ⟨1, rfl⟩ (by decide), card_standardKerdockSet 2 (by decide)⟩

/-- There exists a Kerdock set in `Matrix (Fin 2) (Fin 2) (ZMod 2)`. -/
theorem exists_isKerdockSet_fin_two :
    ∃ K : Finset (Matrix (Fin 2) (Fin 2) (ZMod 2)), IsKerdockSet K :=
  ⟨standardKerdockSet 2 (by decide), isKerdockSet_standardKerdockSet ⟨1, rfl⟩ (by decide)⟩

/-- The empty set is not a Kerdock set in dimension `2`. -/
theorem not_isKerdockSet_empty_fin_two :
    ¬ IsKerdockSet (∅ : Finset (Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
  intro h
  exact Finset.not_nonempty_empty h.nonempty

/-- There exists a finite set of `2 × 2` matrices over `ZMod 2` that is not a Kerdock set. -/
theorem exists_not_isKerdockSet_fin_two :
    ∃ K : Finset (Matrix (Fin 2) (Fin 2) (ZMod 2)), ¬ IsKerdockSet K :=
  ⟨∅, not_isKerdockSet_empty_fin_two⟩

/-- No Kerdock set exists in `Matrix (Fin 3) (Fin 3) (ZMod 2)`. -/
theorem not_isKerdockSet_fin_three (K : Finset (Matrix (Fin 3) (Fin 3) (ZMod 2))) :
    ¬ IsKerdockSet K :=
  not_isKerdockSet_of_odd ⟨1, rfl⟩ (by decide) K

/-- Without the evenness hypothesis of `isKerdockSet_standardKerdockSet`,
`standardKerdockSet 3 (by decide)` is not a Kerdock set. -/
theorem not_isKerdockSet_standardKerdockSet_three :
    ¬ IsKerdockSet (standardKerdockSet 3 (by decide)) :=
  not_isKerdockSet_fin_three (standardKerdockSet 3 (by decide))

end Witnesses

end Matrix

namespace InnerProductGeometry

section Witnesses

/-- At `k = 2`, the CCKS Kerdock family indexes `3` mutually unbiased bases (`12` unit vectors)
forming a projective `2`-design in the `4`-dimensional space `EuclideanSpace ℝ (Fin 2 → ZMod 2)`.
-/
theorem isProjectiveDesign_two_standardKerdockSet_two :
    Fintype.card (Option (Matrix.standardKerdockSet 2 (by decide))) = 3 ∧
      Fintype.card
        (Option (Matrix.standardKerdockSet 2 (by decide)) × (Fin 2 → ZMod 2)) = 12 ∧
      IsMutuallyUnbiasedBases (kerdockMUBFamily (Matrix.standardKerdockSet 2 (by decide))) ∧
      IsProjectiveDesign
        (Function.uncurry (kerdockMUBFamily (Matrix.standardKerdockSet 2 (by decide)))) 2 := by
  refine ⟨?_, ?_, isMutuallyUnbiasedBases_standardKerdockSet ⟨1, rfl⟩ (by decide),
    isProjectiveDesign_two_standardKerdockSet ⟨1, rfl⟩ (by decide)⟩
  · rw [Fintype.card_option, Fintype.card_coe, Matrix.card_standardKerdockSet]
    decide
  · rw [Fintype.card_prod, Fintype.card_option, Fintype.card_coe,
      Matrix.card_standardKerdockSet]
    simp [Fintype.card_fin, ZMod.card]

end Witnesses

end InnerProductGeometry
