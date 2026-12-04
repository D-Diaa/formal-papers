module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Logic.Small.Defs
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Localization.FractionRing

import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.QuillenSuslin.Theorem
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.ULift
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# Ungraded Hilbert Syzygy Theorem, Finite Free Resolutions, and Euler Characteristics

This module develops finite free resolutions of bounded length over rings, their alternating rank
Euler characteristics over fraction fields of integral domains, and the ungraded Hilbert Syzygy
theorem over multivariate polynomial rings `MvPolynomial σ k` over a field `k`.

## Main declarations

* `PaperLib.Module.FiniteFreeResolution`: a bounded-length finite free resolution of an
  `R`-module `M` with explicit rank sequence `rank : ℕ → ℕ`, augmentation `aug`, and
  differentials `diff`.
* `PaperLib.Module.FiniteFreeResolution.ofLinearEquiv`,
  `PaperLib.Module.FiniteFreeResolution.equiv`,
  `PaperLib.Module.FiniteFreeResolution.prepend`,
  `PaperLib.Module.FiniteFreeResolution.pad`,
  `PaperLib.Module.FiniteFreeResolution.padOfLE`,
  `PaperLib.Module.FiniteFreeResolution.moduleFinite`:
  constructors, length-shifting operations, and finiteness of resolved modules.
* `PaperLib.Module.FiniteFreeResolution.alternatingRankSum`,
  `PaperLib.Module.FiniteFreeResolution.alternatingRankSum_eq_finrank_tensor_fractionRing`,
  `PaperLib.Module.FiniteFreeResolution.alternatingRankSum_eq_finrank_baseChange`,
  `PaperLib.Module.FiniteFreeResolution.alternatingRankSum_eq_finrank_fractionRing_span`,
  `PaperLib.Module.FiniteFreeResolution.alternatingRankSum_ideal_eq_one`: alternating rank Euler
  characteristic over `FractionRing R` of an integral domain.
* `PaperLib.MvPolynomial.hasProjectiveDimensionLE`,
  `PaperLib.MvPolynomial.hasProjectiveDimensionLE_ulift`,
  `PaperLib.MvPolynomial.exists_finiteFreeResolution_of_hasProjectiveDimensionLE`,
  `PaperLib.MvPolynomial.hilbert_syzygy`,
  `PaperLib.MvPolynomial.hilbert_syzygy_submodule`,
  `PaperLib.MvPolynomial.hilbert_syzygy_ker`,
  `PaperLib.MvPolynomial.hilbert_syzygy_ker_card`:
  the ungraded Hilbert Syzygy theorem for finite modules, submodules, and matrix kernels over
  `MvPolynomial σ k`.
* `PaperLib.MvPolynomial.finTwoRatIdealVarsResolution`,
  `PaperLib.MvPolynomial.finTwoRatResidueResolution`,
  `PaperLib.MvPolynomial.not_hasProjectiveDimensionLE_finTwo_rat_residue_one`: concrete witnesses
  over `ℚ[X₀, X₁]` demonstrating length-`1` ideal resolutions, length-`2` Koszul resolutions, and
  sharpness of the syzygy length bound.
-/

public section

open scoped TensorProduct

universe u v w w'

namespace PaperLib

namespace Module

/-! ### 1. Bounded finite free resolutions of modules -/

/-- A finite free resolution of length `n` of an `R`-module `M`, consisting of finite-rank free
modules `Fin (rank k) → R` with `rank k = 0` for `n < k`, a surjective augmentation `aug`, and
exact differentials `diff k`. -/
structure FiniteFreeResolution (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module R M]
    (n : ℕ) where
  /-- Rank of the `k`-th free module in the resolution. -/
  rank : ℕ → ℕ
  /-- Vanishing of ranks strictly above the resolution length `n`. -/
  rank_eq_zero : ∀ k, n < k → rank k = 0
  /-- Augmentation map from the degree-`0` free module onto `M`. -/
  aug : (Fin (rank 0) → R) →ₗ[R] M
  /-- Differential from degree `k + 1` to degree `k`. -/
  diff : ∀ k : ℕ, (Fin (rank (k + 1)) → R) →ₗ[R] (Fin (rank k) → R)
  /-- Surjectivity of the augmentation map onto `M`. -/
  surjective_aug : Function.Surjective aug
  /-- Exactness at the degree-`0` free module. -/
  exact_zero : Function.Exact (diff 0) aug
  /-- Exactness at every positive degree `k + 1`. -/
  exact_succ : ∀ k : ℕ, Function.Exact (diff (k + 1)) (diff k)

namespace FiniteFreeResolution

section BasicAPI

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]

/-- For `n < k`, the rank of a length-`n` finite free resolution at degree `k` vanishes. -/
@[simp]
theorem rank_eq_zero_of_lt {n : ℕ} (r : FiniteFreeResolution R M n) {k : ℕ} (hk : n < k) :
    r.rank k = 0 :=
  r.rank_eq_zero k hk

/-- For `n ≤ k`, the differential `r.diff k` has zero domain and is identically `0`. -/
@[simp]
theorem diff_eq_zero_of_le {n : ℕ} (r : FiniteFreeResolution R M n) {k : ℕ} (hk : n ≤ k) :
    r.diff k = 0 := by
  have hzero : r.rank (k + 1) = 0 := r.rank_eq_zero (k + 1) (Nat.lt_succ_of_le hk)
  have hsub : Subsingleton (Fin (r.rank (k + 1)) → R) := by
    rw [hzero]
    infer_instance
  refine LinearMap.ext fun x ↦ ?_
  rw [@Subsingleton.eq_zero _ _ hsub x, map_zero, LinearMap.zero_apply]

/-- A length-`0` finite free resolution has bijective augmentation `r.aug`. -/
theorem bijective_aug_of_zero (r : FiniteFreeResolution R M 0) : Function.Bijective r.aug := by
  refine ⟨(LinearMap.ker_eq_bot.mp ?_), r.surjective_aug⟩
  rw [LinearMap.exact_iff.mp r.exact_zero, r.diff_eq_zero_of_le (Nat.zero_le 0),
    LinearMap.range_zero]

/-- The `R`-linear equivalence `(Fin (r.rank 0) → R) ≃ₗ[R] M` induced by a length-`0`
finite free resolution. -/
noncomputable def augEquivOfZero (r : FiniteFreeResolution R M 0) :
    (Fin (r.rank 0) → R) ≃ₗ[R] M :=
  LinearEquiv.ofBijective r.aug r.bijective_aug_of_zero

/-- For `n ≤ k + 1`, the differential `r.diff k` is injective. -/
theorem injective_diff_of_le {n : ℕ} (r : FiniteFreeResolution R M n) {k : ℕ} (hk : n ≤ k + 1) :
    Function.Injective (r.diff k) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.exact_iff.mp (r.exact_succ k),
    r.diff_eq_zero_of_le hk, LinearMap.range_zero]

/-- In a length-`(n + 1)` finite free resolution, the top differential `r.diff n` is injective. -/
theorem injective_diff_of_succ {n : ℕ} (r : FiniteFreeResolution R M (n + 1)) :
    Function.Injective (r.diff n) :=
  r.injective_diff_of_le le_rfl

/-- Construct a length-`0` finite free resolution from an `R`-linear equivalence
`M ≃ₗ[R] (Fin r₀ → R)`. -/
@[expose]
def ofLinearEquiv {r₀ : ℕ} (e : M ≃ₗ[R] (Fin r₀ → R)) : FiniteFreeResolution R M 0 where
  rank k := match k with
    | 0 => r₀
    | _ + 1 => 0
  rank_eq_zero k hk := by cases k with | zero => omega | succ _ => rfl
  aug := e.symm.toLinearMap
  diff _ := 0
  surjective_aug := e.symm.surjective
  exact_zero := by
    rw [LinearMap.exact_iff, LinearMap.range_zero, LinearMap.ker_eq_bot]
    exact e.symm.injective
  exact_succ k := by
    rw [LinearMap.exact_iff, LinearMap.range_zero, LinearMap.ker_zero]
    exact Submodule.ext fun x ↦ by
      simp only [Submodule.mem_top, Submodule.mem_bot, true_iff]
      exact Subsingleton.elim _ _

/-- The degree-`0` rank of `ofLinearEquiv e` is `r₀`. -/
@[simp]
theorem ofLinearEquiv_rank_zero {r₀ : ℕ} (e : M ≃ₗ[R] (Fin r₀ → R)) :
    (ofLinearEquiv e).rank 0 = r₀ :=
  rfl

/-- The positive-degree rank of `ofLinearEquiv e` is `0`. -/
@[simp]
theorem ofLinearEquiv_rank_succ {r₀ : ℕ} (e : M ≃ₗ[R] (Fin r₀ → R)) (k : ℕ) :
    (ofLinearEquiv e).rank (k + 1) = 0 :=
  rfl

/-- Transport a finite free resolution of `M` along an `R`-linear equivalence `M ≃ₗ[R] N`. -/
@[expose]
def equiv {N : Type w} [AddCommGroup N] [Module R N] {n : ℕ}
    (r : FiniteFreeResolution R M n) (e : M ≃ₗ[R] N) :
    FiniteFreeResolution R N n where
  rank := r.rank
  rank_eq_zero := r.rank_eq_zero
  aug := e.toLinearMap.comp r.aug
  diff := r.diff
  surjective_aug := e.surjective.comp r.surjective_aug
  exact_zero := by
    rw [LinearMap.exact_iff, LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot,
      ← LinearMap.exact_iff.mp r.exact_zero]
  exact_succ := r.exact_succ

/-- Transporting a resolution along a linear equivalence preserves all ranks. -/
@[simp]
theorem equiv_rank {N : Type w} [AddCommGroup N] [Module R N] {n : ℕ}
    (r : FiniteFreeResolution R M n) (e : M ≃ₗ[R] N) (k : ℕ) :
    (r.equiv e).rank k = r.rank k :=
  rfl

/-- Prepend a surjective finite free presentation `f : (Fin r₀ → R) →ₗ[R] M` to a length-`n`
finite free resolution of `LinearMap.ker f`, yielding a length-`(n + 1)` finite free resolution
of `M`. -/
@[expose]
def prepend {r₀ n : ℕ} (f : (Fin r₀ → R) →ₗ[R] M) (hf : Function.Surjective f)
    (res : FiniteFreeResolution R (LinearMap.ker f) n) :
    FiniteFreeResolution R M (n + 1) where
  rank k := match k with
    | 0 => r₀
    | k + 1 => res.rank k
  rank_eq_zero k hk := by
    cases k with
    | zero => omega
    | succ k => exact res.rank_eq_zero k (Nat.succ_lt_succ_iff.mp hk)
  aug := f
  diff k := match k with
    | 0 => (LinearMap.ker f).subtype.comp res.aug
    | k + 1 => res.diff k
  surjective_aug := hf
  exact_zero := by
    rw [LinearMap.exact_iff, LinearMap.range_comp, LinearMap.range_eq_top.mpr res.surjective_aug,
      Submodule.map_top, Submodule.range_subtype]
  exact_succ k := by
    cases k with
    | zero =>
      rw [LinearMap.exact_iff, LinearMap.ker_comp, Submodule.ker_subtype, Submodule.comap_bot,
        ← LinearMap.exact_iff.mp res.exact_zero]
    | succ k => exact res.exact_succ k

/-- Degree-`0` rank of `prepend f hf res` is `r₀`. -/
@[simp]
theorem prepend_rank_zero {r₀ n : ℕ} (f : (Fin r₀ → R) →ₗ[R] M) (hf : Function.Surjective f)
    (res : FiniteFreeResolution R (LinearMap.ker f) n) :
    (prepend f hf res).rank 0 = r₀ :=
  rfl

/-- Rank at degree `k + 1` of `prepend f hf res` is `res.rank k`. -/
@[simp]
theorem prepend_rank_succ {r₀ n : ℕ} (f : (Fin r₀ → R) →ₗ[R] M) (hf : Function.Surjective f)
    (res : FiniteFreeResolution R (LinearMap.ker f) n) (k : ℕ) :
    (prepend f hf res).rank (k + 1) = res.rank k :=
  rfl

/-- Pad a length-`n` finite free resolution with zero ranks to length `n + m`. -/
@[expose]
def pad {n : ℕ} (r : FiniteFreeResolution R M n) (m : ℕ) :
    FiniteFreeResolution R M (n + m) where
  rank := r.rank
  rank_eq_zero k hk := r.rank_eq_zero k (by omega)
  aug := r.aug
  diff := r.diff
  surjective_aug := r.surjective_aug
  exact_zero := r.exact_zero
  exact_succ := r.exact_succ

/-- Padding preserves all ranks. -/
@[simp]
theorem pad_rank {n : ℕ} (r : FiniteFreeResolution R M n) (m k : ℕ) :
    (r.pad m).rank k = r.rank k :=
  rfl

/-- Pad a length-`n` finite free resolution to any length `m ≥ n`. -/
@[expose]
def padOfLE {n m : ℕ} (r : FiniteFreeResolution R M n) (h : n ≤ m) :
    FiniteFreeResolution R M m where
  rank := r.rank
  rank_eq_zero k hk := r.rank_eq_zero k (lt_of_le_of_lt h hk)
  aug := r.aug
  diff := r.diff
  surjective_aug := r.surjective_aug
  exact_zero := r.exact_zero
  exact_succ := r.exact_succ

/-- Padding by an inequality preserves all ranks. -/
@[simp]
theorem padOfLE_rank {n m : ℕ} (r : FiniteFreeResolution R M n) (h : n ≤ m) (k : ℕ) :
    (r.padOfLE h).rank k = r.rank k :=
  rfl

/-- Any module admitting a finite free resolution is finitely generated over `R`. -/
theorem moduleFinite {n : ℕ} (r : FiniteFreeResolution R M n) : Module.Finite R M :=
  Module.Finite.of_surjective r.aug r.surjective_aug

/-- Alternating sum of ranks `∑ k ∈ range (n + 1), (-1)^k * rank k` of a length-`n` finite
free resolution. -/
@[expose]
def alternatingRankSum {n : ℕ} (r : FiniteFreeResolution R M n) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (r.rank k : ℤ)

/-- Definitional formula for `FiniteFreeResolution.alternatingRankSum`. -/
theorem alternatingRankSum_def {n : ℕ} (r : FiniteFreeResolution R M n) :
    r.alternatingRankSum = ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (r.rank k : ℤ) :=
  rfl

/-- Alternating rank sum of a length-`0` resolution equals `r.rank 0`. -/
@[simp]
theorem alternatingRankSum_zero (r : FiniteFreeResolution R M 0) :
    r.alternatingRankSum = (r.rank 0 : ℤ) := by
  simp [alternatingRankSum_def]

/-- Alternating rank sum of `ofLinearEquiv e` equals `r₀`. -/
theorem alternatingRankSum_ofLinearEquiv {r₀ : ℕ} (e : M ≃ₗ[R] (Fin r₀ → R)) :
    (ofLinearEquiv e).alternatingRankSum = (r₀ : ℤ) := by
  simp [alternatingRankSum_zero]

/-- Transporting a resolution along a linear equivalence preserves `alternatingRankSum`. -/
@[simp]
theorem alternatingRankSum_equiv {N : Type w} [AddCommGroup N] [Module R N] {n : ℕ}
    (r : FiniteFreeResolution R M n) (e : M ≃ₗ[R] N) :
    (r.equiv e).alternatingRankSum = r.alternatingRankSum :=
  rfl

/-- Alternating rank sum of `prepend f hf res` equals `(r₀ : ℤ) - res.alternatingRankSum`. -/
@[simp]
theorem alternatingRankSum_prepend {r₀ n : ℕ} (f : (Fin r₀ → R) →ₗ[R] M)
    (hf : Function.Surjective f) (res : FiniteFreeResolution R (LinearMap.ker f) n) :
    (prepend f hf res).alternatingRankSum = (r₀ : ℤ) - res.alternatingRankSum := by
  rw [alternatingRankSum_def, Finset.sum_range_succ', pow_zero, one_mul, prepend_rank_zero,
    alternatingRankSum_def]
  have hsum :
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (k + 1) * ((prepend f hf res).rank (k + 1) : ℤ) =
        - ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (res.rank k : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [prepend_rank_succ, pow_succ', neg_one_mul, neg_mul]
  rw [hsum]
  ring

/-- Padding a resolution preserves its alternating rank sum. -/
@[simp]
theorem alternatingRankSum_pad {n : ℕ} (r : FiniteFreeResolution R M n) (m : ℕ) :
    (r.pad m).alternatingRankSum = r.alternatingRankSum := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (∑ k ∈ Finset.range (n + m + 1 + 1),
      (-1 : ℤ) ^ k * ((r.pad (m + 1)).rank k : ℤ)) = r.alternatingRankSum
    rw [Finset.sum_range_succ, pad_rank, r.rank_eq_zero (n + m + 1) (by omega),
      Nat.cast_zero, mul_zero, add_zero]
    exact ih

/-- Padding a resolution via `padOfLE` preserves its alternating rank sum. -/
@[simp]
theorem alternatingRankSum_padOfLE {n m : ℕ} (r : FiniteFreeResolution R M n) (h : n ≤ m) :
    (r.padOfLE h).alternatingRankSum = r.alternatingRankSum := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact r.alternatingRankSum_pad k

end BasicAPI

/-! ### 2. Rank Euler characteristic over `FractionRing R` -/

section EulerCharacteristic

private noncomputable def tensorFractionRingFinEquiv (R : Type u) [CommRing R] (m : ℕ) :
    (FractionRing R ⊗[R] (Fin m → R)) ≃ₗ[FractionRing R] (Fin m → FractionRing R) :=
  TensorProduct.piScalarRight R (FractionRing R) (FractionRing R) (Fin m)

private theorem finrank_tensor_fractionRing_fin (R : Type u) [CommRing R] [IsDomain R] (m : ℕ) :
    Module.finrank (FractionRing R) (FractionRing R ⊗[R] (Fin m → R)) = m := by
  rw [(tensorFractionRingFinEquiv R m).finrank_eq, Module.finrank_fin_fun]

private theorem alternatingRankSum_eq_finrank_tensor_fractionRing_same
    {R : Type u} [CommRing R] [IsDomain R] :
    ∀ {n : ℕ} {N : Type u} [AddCommGroup N] [Module R N]
      (r : FiniteFreeResolution R N n),
      r.alternatingRankSum = (Module.finrank (FractionRing R) (FractionRing R ⊗[R] N) : ℤ)
  | 0, N, _, _, r => by
    let e := r.augEquivOfZero.baseChange R (FractionRing R) _ _
    rw [r.alternatingRankSum_zero, ← e.finrank_eq, finrank_tensor_fractionRing_fin]
  | n + 1, N, _, _, r => by
    let K := FractionRing R
    have hflat : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
    let f : (Fin (r.rank 0) → R) →ₗ[R] N := r.aug
    let ι : LinearMap.ker f →ₗ[R] (Fin (r.rank 0) → R) := (LinearMap.ker f).subtype
    have hι : Function.Injective ι := Submodule.subtype_injective _
    have hf : Function.Surjective f := r.surjective_aug
    have hex : Function.Exact ι f := LinearMap.exact_subtype_ker_map f
    let ιK : (K ⊗[R] LinearMap.ker f) →ₗ[K] (K ⊗[R] (Fin (r.rank 0) → R)) := ι.baseChange K
    let fK : (K ⊗[R] (Fin (r.rank 0) → R)) →ₗ[K] (K ⊗[R] N) := f.baseChange K
    have hfK : Function.Surjective fK := LinearMap.lTensor_surjective K hf
    have hιK : Function.Injective ιK := Module.Flat.lTensor_preserves_injective_linearMap ι hι
    have hexK : Function.Exact ιK fK := Module.Flat.lTensor_exact K hex
    let rKer : FiniteFreeResolution R (LinearMap.ker f) n :=
      { rank := fun k ↦ r.rank (k + 1)
        rank_eq_zero := fun k hk ↦ r.rank_eq_zero (k + 1) (Nat.succ_lt_succ_iff.mpr hk)
        aug := (r.diff 0).codRestrict (LinearMap.ker f) (r.exact_zero.apply_apply_eq_zero)
        diff := fun k ↦ r.diff (k + 1)
        surjective_aug := fun ⟨x, hx⟩ ↦ by
          obtain ⟨y, hy⟩ := (r.exact_zero x).mp hx
          exact ⟨y, Subtype.ext hy⟩
        exact_zero := fun x ↦ by
          have h := r.exact_succ 0 x
          simp only [Set.mem_range, Subtype.ext_iff] at h ⊢
          exact h
        exact_succ := fun k ↦ r.exact_succ (k + 1) }
    have hsum : r.alternatingRankSum = (r.rank 0 : ℤ) - rKer.alternatingRankSum := by
      rw [alternatingRankSum_def, Finset.sum_range_succ', pow_zero, one_mul, add_comm,
        alternatingRankSum_def, sub_eq_add_neg]
      congr 1
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ', neg_one_mul, neg_mul]
    have ih := alternatingRankSum_eq_finrank_tensor_fractionRing_same rKer
    have hfinite : Module.Finite K (K ⊗[R] (Fin (r.rank 0) → R)) := by
      have : Module.Finite R (Fin (r.rank 0) → R) := inferInstance
      infer_instance
    have hrn := fK.finrank_range_add_finrank_ker
    have hrange : LinearMap.range fK = ⊤ := LinearMap.range_eq_top.mpr hfK
    have hker : LinearMap.ker fK = LinearMap.range ιK := LinearMap.exact_iff.mp hexK
    have eKer : (K ⊗[R] LinearMap.ker f) ≃ₗ[K] LinearMap.ker fK := by
      rw [hker]
      exact LinearEquiv.ofInjective ιK hιK
    have hdimKer : Module.finrank K (LinearMap.ker fK) =
        Module.finrank K (K ⊗[R] LinearMap.ker f) := eKer.symm.finrank_eq
    have hdimRange : Module.finrank K (LinearMap.range fK) = Module.finrank K (K ⊗[R] N) := by
      rw [hrange]
      exact finrank_top K (K ⊗[R] N)
    have hdim0 : Module.finrank K (K ⊗[R] (Fin (r.rank 0) → R)) = r.rank 0 :=
      finrank_tensor_fractionRing_fin R (r.rank 0)
    rw [hdimRange, hdimKer, hdim0] at hrn
    have hrnZ : (Module.finrank (FractionRing R) (FractionRing R ⊗[R] N) : ℤ) +
        (Module.finrank (FractionRing R) (FractionRing R ⊗[R] LinearMap.ker f) : ℤ) =
        (r.rank 0 : ℤ) := by
      exact_mod_cast hrn
    rw [hsum, ih]
    omega

/-- **Rank Euler characteristic of a finite free resolution.** For an integral domain `R` with
fraction field `FractionRing R`, the alternating rank sum of any length-`n` finite free resolution
of `M` equals `Module.finrank (FractionRing R) (FractionRing R ⊗[R] M)`. -/
theorem alternatingRankSum_eq_finrank_tensor_fractionRing {R : Type u} [CommRing R] [IsDomain R]
    {n : ℕ} {M : Type v} [AddCommGroup M] [Module R M] (r : FiniteFreeResolution R M n) :
    r.alternatingRankSum = (Module.finrank (FractionRing R) (FractionRing R ⊗[R] M) : ℤ) := by
  cases n with
  | zero =>
    let e := r.augEquivOfZero.baseChange R (FractionRing R) _ _
    rw [r.alternatingRankSum_zero, ← e.finrank_eq, finrank_tensor_fractionRing_fin]
  | succ n =>
    let K := FractionRing R
    have hflat : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
    let f : (Fin (r.rank 0) → R) →ₗ[R] M := r.aug
    let ι : LinearMap.ker f →ₗ[R] (Fin (r.rank 0) → R) := (LinearMap.ker f).subtype
    have hι : Function.Injective ι := Submodule.subtype_injective _
    have hf : Function.Surjective f := r.surjective_aug
    have hex : Function.Exact ι f := LinearMap.exact_subtype_ker_map f
    let ιK : (K ⊗[R] LinearMap.ker f) →ₗ[K] (K ⊗[R] (Fin (r.rank 0) → R)) := ι.baseChange K
    let fK : (K ⊗[R] (Fin (r.rank 0) → R)) →ₗ[K] (K ⊗[R] M) := f.baseChange K
    have hfK : Function.Surjective fK := LinearMap.lTensor_surjective K hf
    have hιK : Function.Injective ιK := Module.Flat.lTensor_preserves_injective_linearMap ι hι
    have hexK : Function.Exact ιK fK := Module.Flat.lTensor_exact K hex
    let rKer : FiniteFreeResolution R (LinearMap.ker f) n :=
      { rank := fun k ↦ r.rank (k + 1)
        rank_eq_zero := fun k hk ↦ r.rank_eq_zero (k + 1) (Nat.succ_lt_succ_iff.mpr hk)
        aug := (r.diff 0).codRestrict (LinearMap.ker f) (r.exact_zero.apply_apply_eq_zero)
        diff := fun k ↦ r.diff (k + 1)
        surjective_aug := fun ⟨x, hx⟩ ↦ by
          obtain ⟨y, hy⟩ := (r.exact_zero x).mp hx
          exact ⟨y, Subtype.ext hy⟩
        exact_zero := fun x ↦ by
          have h := r.exact_succ 0 x
          simp only [Set.mem_range, Subtype.ext_iff] at h ⊢
          exact h
        exact_succ := fun k ↦ r.exact_succ (k + 1) }
    have hsum : r.alternatingRankSum = (r.rank 0 : ℤ) - rKer.alternatingRankSum := by
      rw [alternatingRankSum_def, Finset.sum_range_succ', pow_zero, one_mul, add_comm,
        alternatingRankSum_def, sub_eq_add_neg]
      congr 1
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ', neg_one_mul, neg_mul]
    have ih := alternatingRankSum_eq_finrank_tensor_fractionRing_same rKer
    have hfinite : Module.Finite K (K ⊗[R] (Fin (r.rank 0) → R)) := by
      have : Module.Finite R (Fin (r.rank 0) → R) := inferInstance
      infer_instance
    have hrn := fK.finrank_range_add_finrank_ker
    have hrange : LinearMap.range fK = ⊤ := LinearMap.range_eq_top.mpr hfK
    have hker : LinearMap.ker fK = LinearMap.range ιK := LinearMap.exact_iff.mp hexK
    have eKer : (K ⊗[R] LinearMap.ker f) ≃ₗ[K] LinearMap.ker fK := by
      rw [hker]
      exact LinearEquiv.ofInjective ιK hιK
    have hdimKer : Module.finrank K (LinearMap.ker fK) =
        Module.finrank K (K ⊗[R] LinearMap.ker f) := eKer.symm.finrank_eq
    have hdimRange : Module.finrank K (LinearMap.range fK) = Module.finrank K (K ⊗[R] M) := by
      rw [hrange]
      exact finrank_top K (K ⊗[R] M)
    have hdim0 : Module.finrank K (K ⊗[R] (Fin (r.rank 0) → R)) = r.rank 0 :=
      finrank_tensor_fractionRing_fin R (r.rank 0)
    rw [hdimRange, hdimKer, hdim0] at hrn
    have hrnZ : (Module.finrank (FractionRing R) (FractionRing R ⊗[R] M) : ℤ) +
        (Module.finrank (FractionRing R) (FractionRing R ⊗[R] LinearMap.ker f) : ℤ) =
        (r.rank 0 : ℤ) := by
      exact_mod_cast hrn
    rw [hsum, ih]
    omega

/-- For any submodule `M ≤ P` over an integral domain `R` admitting a finite free resolution,
the alternating rank sum equals the `FractionRing R`-dimension of the base-changed submodule
`M.baseChange (FractionRing R)`. -/
theorem alternatingRankSum_eq_finrank_baseChange {R : Type u} [CommRing R] [IsDomain R]
    {P : Type v} [AddCommGroup P] [Module R P] {M : Submodule R P} {n : ℕ}
    (r : FiniteFreeResolution R M n) :
    r.alternatingRankSum =
      (Module.finrank (FractionRing R) (M.baseChange (FractionRing R)) : ℤ) := by
  have hflat : Module.Flat R (FractionRing R) := IsLocalization.flat _ (nonZeroDivisors R)
  rw [r.alternatingRankSum_eq_finrank_tensor_fractionRing,
    (Submodule.toBaseChange.toLinearEquiv (FractionRing R) M).finrank_eq]

/-- For a submodule `M ≤ (ι → R)` with `[Finite ι]` over an integral domain `R`, the alternating
rank sum of a finite free resolution of `M` equals the `FractionRing R`-dimension of the span
of the image of `M` inside `ι → FractionRing R`. -/
theorem alternatingRankSum_eq_finrank_fractionRing_span {R : Type u} [CommRing R] [IsDomain R]
    {ι : Type w} [Finite ι] {M : Submodule R (ι → R)} {n : ℕ}
    (r : FiniteFreeResolution R M n) :
    r.alternatingRankSum =
      (Module.finrank (FractionRing R) (Submodule.span (FractionRing R)
        ((fun v : ι → R ↦ fun i ↦ algebraMap R (FractionRing R) (v i)) '' (M : Set (ι → R)))) :
        ℤ) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let K := FractionRing R
  let ePi := TensorProduct.piScalarRight R K K ι
  have hflat : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
  let emb : (K ⊗[R] M) →ₗ[K] (ι → K) := ePi.toLinearMap.comp (M.subtype.baseChange K)
  have hemb : Function.Injective emb :=
    ePi.injective.comp
      (Module.Flat.lTensor_preserves_injective_linearMap M.subtype M.injective_subtype)
  have hrange : LinearMap.range emb = Submodule.span K
      ((fun v : ι → R ↦ fun i ↦ algebraMap R K (v i)) '' (M : Set (ι → R))) := by
    rw [LinearMap.range_comp, ← Submodule.baseChange, Submodule.baseChange_eq_span]
    have hmap : Submodule.map ePi.toLinearMap
        (Submodule.span K (M.map (TensorProduct.mk R K (ι → R) 1))) =
        Submodule.span K
          ((fun v : ι → R ↦ fun i ↦ algebraMap R K (v i)) '' (M : Set (ι → R))) := by
      rw [Submodule.map_span]
      congr 1
      ext y
      simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_map, TensorProduct.mk_apply,
        LinearEquiv.coe_coe]
      constructor
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        refine ⟨v, hv, ?_⟩
        ext i
        simp [ePi, Algebra.smul_def]
      · rintro ⟨v, hv, rfl⟩
        refine ⟨1 ⊗ₜ[R] v, ⟨v, hv, rfl⟩, ?_⟩
        ext i
        simp [ePi, Algebra.smul_def]
    exact hmap
  rw [r.alternatingRankSum_eq_finrank_tensor_fractionRing, ← hrange,
    (LinearEquiv.ofInjective emb hemb).finrank_eq]

/-- Any nonzero ideal `I` of an integral domain `R` admitting a finite free resolution has
alternating rank sum equal to `1`. -/
theorem alternatingRankSum_ideal_eq_one {R : Type u} [CommRing R] [IsDomain R]
    {I : Ideal R} (hI : I ≠ ⊥) {n : ℕ} (r : FiniteFreeResolution R I n) :
    r.alternatingRankSum = 1 := by
  let K := FractionRing R
  let M : Submodule R (Unit → R) :=
    Submodule.comap (LinearEquiv.funUnique Unit R R).toLinearMap (I : Submodule R R)
  have hsub : Submodule.span K
      ((fun v : Unit → R ↦ fun i ↦ algebraMap R K (v i)) '' (M : Set (Unit → R))) = ⊤ := by
    rw [eq_top_iff]
    intro f _
    obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    have hxK : algebraMap R K x ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hx0)
    let v : Unit → R := fun _ ↦ x
    have hv : v ∈ M := by
      simpa [M, v] using hxI
    have hmem : (fun i ↦ algebraMap R K (v i)) ∈ Submodule.span K
        ((fun v : Unit → R ↦ fun i ↦ algebraMap R K (v i)) '' (M : Set (Unit → R))) :=
      Submodule.subset_span ⟨v, hv, rfl⟩
    have hf_eq : (f () * (algebraMap R K x)⁻¹) • (fun _ : Unit ↦ algebraMap R K x) = f := by
      ext i
      cases i
      simp [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hxK]
    simpa [v, hf_eq] using Submodule.smul_mem _ (f () * (algebraMap R K x)⁻¹) hmem
  let e : I ≃ₗ[R] M :=
    { toFun x := ⟨fun _ ↦ x.1, x.2⟩
      invFun y := ⟨y.1 (), y.2⟩
      left_inv _ := rfl
      right_inv y := Subtype.ext (funext fun i ↦ by cases i; rfl)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  rw [← r.alternatingRankSum_equiv e, alternatingRankSum_eq_finrank_fractionRing_span, hsub,
    finrank_top, Module.finrank_pi, Fintype.card_unit, Nat.cast_one]

end EulerCharacteristic

end FiniteFreeResolution

end Module

/-! ### 3. The ungraded Hilbert Syzygy theorem over `MvPolynomial σ k` -/

namespace MvPolynomial

open CategoryTheory

section HilbertSyzygy

private theorem exists_split_linearCombination_of_field (B M : Type*) [Field B] [AddCommGroup M]
    [Module B M] :
    ∃ s : M →ₗ[B] (M →₀ B),
      (∀ m, Finsupp.linearCombination B id (s m) = m) ∧
      (∀ (b : B) (x : M), s (b • x) = b • s x) := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (Finsupp.linearCombination B id)
    LinearMap.id (Finsupp.linearCombination_id_surjective B M)
  exact ⟨s, fun m ↦ LinearMap.congr_fun hs m, s.map_smul⟩

private theorem moduleProjective_of_ringEquiv_field {A B : Type*} [Ring A] [Field B]
    (e : A ≃+* B) {M : Type*} [AddCommGroup M] [Module A M] :
    Module.Projective A M := by
  let mB : Module B M := Module.compHom M e.symm.toRingHom
  obtain ⟨s, hsm, hsmul⟩ := @exists_split_linearCombination_of_field B M _ _ mB
  let sA : M →ₗ[A] (M →₀ A) :=
    { toFun m := (s m).mapRange e.symm (map_zero e.symm)
      map_add' x y := by ext m; simp [map_add]
      map_smul' a x := by
        ext m
        have hax : a • x = @SMul.smul B M mB.toSMul (e a) x := by
          change a • x = e.symm (e a) • x
          rw [e.symm_apply_apply]
        have hsx : s (a • x) = e a • s x := hax ▸ hsmul (e a) x
        change e.symm ((s (a • x)) m) = a * e.symm ((s x) m)
        rw [hsx, Finsupp.smul_apply, smul_eq_mul, map_mul, e.symm_apply_apply] }
  refine Module.Projective.of_split sA (Finsupp.linearCombination A id) ?_
  apply LinearMap.ext
  intro m
  change Finsupp.linearCombination A id ((s m).mapRange e.symm (map_zero e.symm)) = m
  rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by intro; exact zero_smul A _)]
  calc
    (s m).sum (fun x b ↦ (e.symm b) • x)
        = (s m).sum (fun x b ↦ @SMul.smul B M mB.toSMul b x) := Finsupp.sum_congr fun _ _ ↦ rfl
    _ = m := hsm m

/-- Over a field `k` and finite variable type `σ`, every `MvPolynomial σ k`-module in a universe
`w` accommodating `MvPolynomial σ k` has projective dimension at most `Fintype.card σ`. -/
theorem hasProjectiveDimensionLE {k : Type u} [Field k] {σ : Type v} [Fintype σ]
    (M : ModuleCat.{w} (MvPolynomial σ k)) [Small.{w} (MvPolynomial σ k)] :
    HasProjectiveDimensionLE M (Fintype.card σ) := by
  have hdim : ringKrullDim (MvPolynomial σ k) ≤ (Fintype.card σ : ℕ) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_eq_fintype_card]
  exact TauCeti.IsRegularRing.hasProjectiveDimensionLE hdim M

/-- Arbitrary-universe form of `MvPolynomial.hasProjectiveDimensionLE` via `ULift.{max u v} M`. -/
theorem hasProjectiveDimensionLE_ulift {k : Type u} [Field k] {σ : Type v} [Fintype σ]
    (M : Type w) [AddCommGroup M] [Module (MvPolynomial σ k) M] :
    HasProjectiveDimensionLE (ModuleCat.of (MvPolynomial σ k) (ULift.{max u v} M))
      (Fintype.card σ) := by
  have : Small.{max u v w} (MvPolynomial σ k) := small_max.{w, max u v} _
  exact hasProjectiveDimensionLE _

private theorem exists_finiteFreeResolution_of_hasProjectiveDimensionLE_aux
    {k : Type u} [Field k] {σ : Type v} [Finite σ] :
    ∀ (n : ℕ) (N : Type (max u v w)) [AddCommGroup N] [Module (MvPolynomial σ k) N]
      [Module.Finite (MvPolynomial σ k) N],
      HasProjectiveDimensionLE (ModuleCat.of (MvPolynomial σ k) N) n →
        Nonempty (Module.FiniteFreeResolution (MvPolynomial σ k) N n)
  | 0, N, _, _, _, hpd => by
    let A := MvPolynomial σ k
    have : Small.{max u v w} A := small_max.{w, max u v} _
    have : CategoryTheory.Projective (ModuleCat.of A N) :=
      (CategoryTheory.projective_iff_hasProjectiveDimensionLE_zero _).mpr hpd
    have : Module.Projective A N :=
      ModuleCat.projective_of_module_projective (ModuleCat.of A N)
    obtain ⟨r, ⟨e⟩⟩ := MvPolynomial.exists_linearEquiv_fin_of_projective_mvPolynomial
      (R := k) (σ := σ) (M := N)
    exact ⟨Module.FiniteFreeResolution.ofLinearEquiv e⟩
  | n + 1, N, _, _, _, hpd => by
    let A := MvPolynomial σ k
    have : Small.{max u v w} A := small_max.{w, max u v} _
    obtain ⟨r₀, g, hg⟩ := Module.Finite.exists_fin' A N
    let f : ULift.{w} (Fin r₀ → A) →ₗ[A] N := g.comp ULift.moduleEquiv.toLinearMap
    have hf : Function.Surjective f := hg.comp ULift.moduleEquiv.surjective
    have hker_pd : HasProjectiveDimensionLE (ModuleCat.of A (LinearMap.ker f)) n :=
      (f.hasProjectiveDimensionLE_succ_iff_ker hf n).mp hpd
    have : IsNoetherianRing A := MvPolynomial.isNoetherianRing
    have : Module.Finite A (LinearMap.ker f) := Module.IsNoetherian.finite A _
    obtain ⟨res⟩ := exists_finiteFreeResolution_of_hasProjectiveDimensionLE_aux
      n (LinearMap.ker f) hker_pd
    let eKer : LinearMap.ker f ≃ₗ[A] LinearMap.ker g :=
      { toFun x := ⟨x.1.down, x.2⟩
        invFun y := ⟨⟨y.1⟩, y.2⟩
        left_inv x := by cases x; rfl
        right_inv y := by cases y; rfl
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    exact ⟨(res.equiv eKer).prepend g hg⟩

/-- Over `MvPolynomial σ k` with `k` a field and `σ` finite, any finitely generated module `M`
whose `ULift.{max u v}` has projective dimension at most `n` admits a finite free resolution of
length `n`. -/
theorem exists_finiteFreeResolution_of_hasProjectiveDimensionLE
    {k : Type u} [Field k] {σ : Type v} [Finite σ]
    {M : Type w} [AddCommGroup M] [Module (MvPolynomial σ k) M]
    [Module.Finite (MvPolynomial σ k) M] {n : ℕ}
    (hpd : HasProjectiveDimensionLE
      (ModuleCat.of (MvPolynomial σ k) (ULift.{max u v} M)) n) :
    Nonempty (Module.FiniteFreeResolution (MvPolynomial σ k) M n) := by
  obtain ⟨res⟩ := exists_finiteFreeResolution_of_hasProjectiveDimensionLE_aux
    n (ULift.{max u v} M) hpd
  exact ⟨res.equiv ULift.moduleEquiv⟩

/-- **Ungraded Hilbert Syzygy Theorem.** Every finitely generated module `M` over
`MvPolynomial σ k` (`k` a field, `σ` finite) admits a finite free resolution of length
`Fintype.card σ`. -/
theorem hilbert_syzygy {k : Type u} [Field k] {σ : Type v} [Fintype σ]
    {M : Type w} [AddCommGroup M] [Module (MvPolynomial σ k) M]
    [Module.Finite (MvPolynomial σ k) M] :
    Nonempty (Module.FiniteFreeResolution (MvPolynomial σ k) M (Fintype.card σ)) :=
  exists_finiteFreeResolution_of_hasProjectiveDimensionLE (hasProjectiveDimensionLE_ulift M)

/-- **Hilbert Syzygy Theorem for submodules of finite free modules.** Every submodule
`M ≤ (ι → MvPolynomial σ k)` (with `[Finite ι]`, `k` a field, `σ` finite) admits a finite free
resolution of length `Fintype.card σ - 1`. -/
theorem hilbert_syzygy_submodule {k : Type u} [Field k] {σ : Type v} [Fintype σ]
    {ι : Type w} [Finite ι] (M : Submodule (MvPolynomial σ k) (ι → MvPolynomial σ k)) :
    Nonempty (Module.FiniteFreeResolution (MvPolynomial σ k) M (Fintype.card σ - 1)) := by
  classical
  let A := MvPolynomial σ k
  have : IsNoetherianRing A := MvPolynomial.isNoetherianRing
  have : Fintype ι := Fintype.ofFinite ι
  have : Module.Finite A M := Module.IsNoetherian.finite A M
  by_cases h0 : Fintype.card σ = 0
  · have : IsEmpty σ := Fintype.card_eq_zero_iff.mp h0
    let e : A ≃+* k := MvPolynomial.isEmptyRingEquiv k σ
    have : Module.Projective A M := moduleProjective_of_ringEquiv_field e
    have : Module.Projective A (ULift.{max u v} M) := inferInstance
    have : CategoryTheory.Projective (ModuleCat.of A (ULift.{max u v} M)) :=
      ModuleCat.projective_of_categoryTheory_projective _
    have hpd : HasProjectiveDimensionLE (ModuleCat.of A (ULift.{max u v} M)) 0 :=
      (CategoryTheory.projective_iff_hasProjectiveDimensionLE_zero _).mp this
    rw [h0, Nat.zero_sub]
    exact exists_finiteFreeResolution_of_hasProjectiveDimensionLE hpd
  · have hsucc : Fintype.card σ - 1 + 1 = Fintype.card σ :=
      Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)
    have : Small.{max u v w} A := small_max.{w, max u v} _
    have hpdQ : HasProjectiveDimensionLE
        (ModuleCat.of A ((ι → A) ⧸ M)) (Fintype.card σ - 1 + 1) := by
      rw [hsucc]
      exact hasProjectiveDimensionLE (ModuleCat.of A ((ι → A) ⧸ M))
    have hpdKer : HasProjectiveDimensionLE (ModuleCat.of A (LinearMap.ker M.mkQ))
        (Fintype.card σ - 1) :=
      (M.mkQ.hasProjectiveDimensionLE_succ_iff_ker M.mkQ_surjective (Fintype.card σ - 1)).mp hpdQ
    let eKer : LinearMap.ker M.mkQ ≃ₗ[A] ULift.{max u v} M :=
      (LinearEquiv.ofEq _ _ (Submodule.ker_mkQ M)).trans ULift.moduleEquiv.symm
    have hpdM : HasProjectiveDimensionLE (ModuleCat.of A (ULift.{max u v} M))
        (Fintype.card σ - 1) :=
      CategoryTheory.hasProjectiveDimensionLT_of_iso eKer.toModuleIso (Fintype.card σ - 1 + 1)
    exact exists_finiteFreeResolution_of_hasProjectiveDimensionLE hpdM

/-- **Hilbert Syzygy Theorem for syzygy kernels.** For any `MvPolynomial σ k`-linear map
`T : (ι → MvPolynomial σ k) →ₗ (κ → MvPolynomial σ k)` with `[Finite ι]`,
`LinearMap.ker T` admits a finite free resolution of length `Fintype.card σ - 1`. -/
theorem hilbert_syzygy_ker {k : Type u} [Field k] {σ : Type v} [Fintype σ]
    {ι : Type w} {κ : Type w'} [Finite ι]
    (T : (ι → MvPolynomial σ k) →ₗ[MvPolynomial σ k] (κ → MvPolynomial σ k)) :
    Nonempty (Module.FiniteFreeResolution (MvPolynomial σ k) (LinearMap.ker T)
      (Fintype.card σ - 1)) :=
  hilbert_syzygy_submodule (LinearMap.ker T)

/-- Corollary of `MvPolynomial.hilbert_syzygy_ker` giving a resolution padded to length
`Fintype.card σ`. -/
theorem hilbert_syzygy_ker_card {k : Type u} [Field k] {σ : Type v} [Fintype σ]
    {ι : Type w} {κ : Type w'} [Finite ι]
    (T : (ι → MvPolynomial σ k) →ₗ[MvPolynomial σ k] (κ → MvPolynomial σ k)) :
    Nonempty (Module.FiniteFreeResolution (MvPolynomial σ k) (LinearMap.ker T) (Fintype.card σ)) :=
  let ⟨res⟩ := hilbert_syzygy_ker T
  ⟨res.padOfLE (Nat.sub_le _ _)⟩

end HilbertSyzygy

/-! ### 4. Concrete witnesses and sharpness over `ℚ[X₀, X₁]` -/

section Witnesses

private theorem finTwo_rat_syzygy_X0_X1 {v : Fin 2 → MvPolynomial (Fin 2) ℚ}
    (hv : v 0 * MvPolynomial.X 0 + v 1 * MvPolynomial.X 1 = 0) :
    ∃ w : MvPolynomial (Fin 2) ℚ, w * MvPolynomial.X 1 = v 0 ∧ -w * MvPolynomial.X 0 = v 1 := by
  let e := MvPolynomial.finSuccEquiv ℚ 1
  have hv' := congrArg e hv
  rw [map_add, map_mul, map_mul, MvPolynomial.finSuccEquiv_X_zero,
    show (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) = MvPolynomial.X (Fin.succ 0)
      from rfl, MvPolynomial.finSuccEquiv_X_succ] at hv'
  have heval := congrArg (Polynomial.eval 0) hv'
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, mul_zero, zero_add,
    Polynomial.eval_C, map_zero, Polynomial.eval_zero] at heval
  have hX0 : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ≠ 0 := MvPolynomial.X_ne_zero 0
  have hc0 : (e (v 1)).coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact mul_eq_zero.mp heval |>.resolve_right hX0
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr hc0
  let c : MvPolynomial (Fin 2) ℚ := e.symm q
  have hv1 : v 1 = MvPolynomial.X 0 * c := by
    apply e.injective
    rw [hq, map_mul, MvPolynomial.finSuccEquiv_X_zero]
    simp [c]
  refine ⟨-c, ?_, by rw [neg_neg, hv1, mul_comm]⟩
  have hmul : (v 0 - (-c) * MvPolynomial.X 1) * MvPolynomial.X 0 = 0 := by
    calc
      (v 0 - (-c) * MvPolynomial.X 1) * MvPolynomial.X 0
          = v 0 * MvPolynomial.X 0 + (MvPolynomial.X 0 * c) * MvPolynomial.X 1 := by ring
      _ = v 0 * MvPolynomial.X 0 + v 1 * MvPolynomial.X 1 := by rw [← hv1]
      _ = 0 := hv
  have hX0' : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ≠ 0 := MvPolynomial.X_ne_zero 0
  exact sub_eq_zero.mp (mul_eq_zero.mp hmul |>.resolve_right hX0') |>.symm

/-- Length-`1` finite free resolution of the ideal `(X₀, X₁)` over `ℚ[X₀, X₁]` with ranks
`(2, 1)` and alternating rank sum `1`. -/
noncomputable def finTwoRatIdealVarsResolution :
    Module.FiniteFreeResolution (MvPolynomial (Fin 2) ℚ)
      (Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ), MvPolynomial.X 1}) 1 where
  rank k := match k with
    | 0 => 2
    | 1 => 1
    | _ + 2 => 0
  rank_eq_zero k hk := by
    rcases k with _ | _ | k
    · omega
    · omega
    · rfl
  aug :=
    { toFun v := ⟨v 0 * MvPolynomial.X 0 + v 1 * MvPolynomial.X 1,
        Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))⟩
      map_add' u v := Subtype.ext (by
        change (u + v) 0 * MvPolynomial.X 0 + (u + v) 1 * MvPolynomial.X 1 =
          (u 0 * MvPolynomial.X 0 + u 1 * MvPolynomial.X 1) +
            (v 0 * MvPolynomial.X 0 + v 1 * MvPolynomial.X 1)
        simp only [Pi.add_apply]
        ring)
      map_smul' a v := Subtype.ext (by
        change (a • v) 0 * MvPolynomial.X 0 + (a • v) 1 * MvPolynomial.X 1 =
          a * (v 0 * MvPolynomial.X 0 + v 1 * MvPolynomial.X 1)
        simp only [Pi.smul_apply, smul_eq_mul]
        ring) }
  diff k := match k with
    | 0 =>
      { toFun w i := if i = 0 then w 0 * MvPolynomial.X 1 else -w 0 * MvPolynomial.X 0
        map_add' u v := funext fun i ↦ by fin_cases i <;> simp [add_mul, add_comm]
        map_smul' a v := funext fun i ↦ by
          fin_cases i <;> simp [mul_assoc] }
    | _ + 1 => 0
  surjective_aug := fun ⟨y, hy⟩ ↦ by
    obtain ⟨v0, v1, hy'⟩ := Submodule.mem_span_pair.mp hy
    refine ⟨![v0, v1], Subtype.ext ?_⟩
    simpa [smul_eq_mul] using hy'
  exact_zero v := by
    constructor
    · intro hv
      have hv0 : v 0 * MvPolynomial.X 0 + v 1 * MvPolynomial.X 1 = 0 := congrArg Subtype.val hv
      obtain ⟨w, hw0, hw1⟩ := finTwo_rat_syzygy_X0_X1 hv0
      refine ⟨fun _ ↦ w, funext fun i ↦ ?_⟩
      fin_cases i
      · exact hw0
      · exact hw1
    · rintro ⟨w, rfl⟩
      apply Subtype.ext
      change (w 0 * MvPolynomial.X 1) * MvPolynomial.X 0 +
        (-w 0 * MvPolynomial.X 0) * MvPolynomial.X 1 = 0
      ring
  exact_succ k x := by
    cases k with
    | zero =>
      constructor
      · intro hx
        have h0 := congrFun hx 0
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, ↓reduceIte] at h0
        have hX1 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) ≠ 0 :=
          MvPolynomial.X_ne_zero 1
        have hx0 : x 0 = 0 := mul_eq_zero.mp h0 |>.resolve_right hX1
        refine ⟨0, funext fun i ↦ ?_⟩
        fin_cases i
        exact hx0.symm
      · rintro ⟨y, rfl⟩
        funext i
        fin_cases i <;> simp
    | succ k =>
      constructor
      · intro _
        refine ⟨0, ?_⟩
        apply Subsingleton.elim
      · rintro ⟨_, rfl⟩
        simp

/-- Ranks and alternating rank sum of `finTwoRatIdealVarsResolution`. -/
@[simp]
theorem finTwo_rat_ideal_vars_resolution_ranks :
    finTwoRatIdealVarsResolution.rank 0 = 2 ∧
      finTwoRatIdealVarsResolution.rank 1 = 1 ∧
      finTwoRatIdealVarsResolution.alternatingRankSum = 1 := by
  refine ⟨rfl, rfl, ?_⟩
  simp [Module.FiniteFreeResolution.alternatingRankSum_def, Finset.sum_range_succ,
    finTwoRatIdealVarsResolution]

/-- Length-`2` Koszul finite free resolution of `ℚ[X₀, X₁] ⧸ (X₀, X₁)` with ranks `(1, 2, 1)`
and alternating rank sum `0`. -/
noncomputable def finTwoRatResidueResolution :
    Module.FiniteFreeResolution (MvPolynomial (Fin 2) ℚ)
      (MvPolynomial (Fin 2) ℚ ⧸
        Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ), MvPolynomial.X 1}) 2 :=
  let A := MvPolynomial (Fin 2) ℚ
  let I : Ideal A := Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1}
  let e1 : (Fin 1 → A) ≃ₗ[A] A := LinearEquiv.funUnique (Fin 1) A A
  let f : (Fin 1 → A) →ₗ[A] (A ⧸ I) := I.mkQ.comp e1.toLinearMap
  let eKer : I ≃ₗ[A] LinearMap.ker f :=
    { toFun x := ⟨e1.symm x.1, by
        rw [LinearMap.mem_ker]
        change I.mkQ (e1 (e1.symm x.1)) = 0
        rw [e1.apply_symm_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact x.2⟩
      invFun y := ⟨e1 y.1, by
        have hy : I.mkQ (e1 y.1) = 0 := y.2
        rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hy⟩
      left_inv x := Subtype.ext (e1.apply_symm_apply x.1)
      right_inv y := Subtype.ext (e1.symm_apply_apply y.1)
      map_add' _ _ := Subtype.ext (map_add e1.symm _ _)
      map_smul' a _ := Subtype.ext (map_smul e1.symm a _) }
  (finTwoRatIdealVarsResolution.equiv eKer).prepend f (I.mkQ_surjective.comp e1.surjective)

/-- Ranks and alternating rank sum of `finTwoRatResidueResolution`. -/
@[simp]
theorem finTwo_rat_residue_resolution_ranks :
    finTwoRatResidueResolution.rank 0 = 1 ∧
      finTwoRatResidueResolution.rank 1 = 2 ∧
      finTwoRatResidueResolution.rank 2 = 1 ∧
      finTwoRatResidueResolution.alternatingRankSum = 0 := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  rw [finTwoRatResidueResolution, Module.FiniteFreeResolution.alternatingRankSum_prepend,
    Module.FiniteFreeResolution.alternatingRankSum_equiv]
  simp

/-- **Negative sharpness witness.** The residue module `ℚ[X₀, X₁] ⧸ (X₀, X₁)` does not have
projective dimension `≤ 1`, so Hilbert's syzygy bound `Fintype.card (Fin 2) = 2` is sharp. -/
theorem not_hasProjectiveDimensionLE_finTwo_rat_residue_one :
    ¬ HasProjectiveDimensionLE
      (ModuleCat.of (MvPolynomial (Fin 2) ℚ)
        (MvPolynomial (Fin 2) ℚ ⧸
          Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ), MvPolynomial.X 1}))
      1 := by
  intro hpd
  let A := MvPolynomial (Fin 2) ℚ
  let I : Ideal A := Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1}
  let f : A →ₗ[A] (A ⧸ I) := I.mkQ
  have hker_pd : HasProjectiveDimensionLE (ModuleCat.of A (LinearMap.ker f)) 0 :=
    (f.hasProjectiveDimensionLE_succ_iff_ker I.mkQ_surjective 0).mp hpd
  have hker_cat_proj : CategoryTheory.Projective (ModuleCat.of A (LinearMap.ker f)) :=
    (CategoryTheory.projective_iff_hasProjectiveDimensionLE_zero _).mpr hker_pd
  have : Small.{0} A := inferInstance
  have hker_proj : Module.Projective A (LinearMap.ker f) :=
    ModuleCat.projective_of_module_projective (ModuleCat.of A (LinearMap.ker f))
  let eKer : LinearMap.ker f ≃ₗ[A] I := LinearEquiv.ofEq _ _ (Submodule.ker_mkQ I)
  have hI_proj : Module.Projective A I := Module.Projective.of_equiv eKer
  have hI_fin : Module.Finite A I := finTwoRatIdealVarsResolution.moduleFinite
  obtain ⟨r, ⟨eI⟩⟩ := MvPolynomial.exists_linearEquiv_fin_of_projective_mvPolynomial
    (R := ℚ) (σ := Fin 2) (M := I)
  let K := FractionRing A
  have hr_eq : (1 : ℤ) = (r : ℤ) := by
    have h1 := finTwoRatIdealVarsResolution.alternatingRankSum_eq_finrank_tensor_fractionRing
    have h2 : finTwoRatIdealVarsResolution.alternatingRankSum = 1 :=
      finTwo_rat_ideal_vars_resolution_ranks.2.2
    have hfin : Module.finrank K (K ⊗[A] I) = r := by
      rw [(eI.baseChange A K _ _).finrank_eq,
        (TensorProduct.piScalarRight A K K (Fin r)).finrank_eq, Module.finrank_fin_fun]
    rw [h2, hfin] at h1
    exact h1
  have hr : r = 1 := by omega
  let e1 : I ≃ₗ[A] A := eI.trans ((LinearEquiv.funCongrLeft A A (finCongr hr).symm).trans
    (LinearEquiv.funUnique (Fin 1) A A))
  let g : I := e1.symm 1
  have hmem0 : (MvPolynomial.X (0 : Fin 2) : A) ∈ I := Ideal.subset_span (Set.mem_insert _ _)
  have hmem1 : (MvPolynomial.X (1 : Fin 2) : A) ∈ I :=
    Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  obtain ⟨a0, ha0⟩ : ∃ a : A, a * g.1 = MvPolynomial.X 0 := by
    refine ⟨e1 ⟨MvPolynomial.X 0, hmem0⟩, ?_⟩
    have h : e1 ⟨MvPolynomial.X 0, hmem0⟩ • g = ⟨MvPolynomial.X 0, hmem0⟩ := by
      change e1 ⟨MvPolynomial.X 0, hmem0⟩ • e1.symm 1 = ⟨MvPolynomial.X 0, hmem0⟩
      rw [← map_smul, smul_eq_mul, mul_one, e1.symm_apply_apply]
    simpa [smul_eq_mul] using congrArg Subtype.val h
  obtain ⟨a1, ha1⟩ : ∃ a : A, a * g.1 = MvPolynomial.X 1 := by
    refine ⟨e1 ⟨MvPolynomial.X 1, hmem1⟩, ?_⟩
    have h : e1 ⟨MvPolynomial.X 1, hmem1⟩ • g = ⟨MvPolynomial.X 1, hmem1⟩ := by
      change e1 ⟨MvPolynomial.X 1, hmem1⟩ • e1.symm 1 = ⟨MvPolynomial.X 1, hmem1⟩
      rw [← map_smul, smul_eq_mul, mul_one, e1.symm_apply_apply]
    simpa [smul_eq_mul] using congrArg Subtype.val h
  have hg_ne : g.1 ≠ 0 := fun hg0 ↦ by
    rw [hg0, mul_zero] at ha0
    exact MvPolynomial.X_ne_zero 0 ha0.symm
  have ha0_ne : a0 ≠ 0 := fun ha ↦ by
    rw [ha, zero_mul] at ha0
    exact MvPolynomial.X_ne_zero 0 ha0.symm
  have ha1_ne : a1 ≠ 0 := fun ha ↦ by
    rw [ha, zero_mul] at ha1
    exact MvPolynomial.X_ne_zero 1 ha1.symm
  have hd0 : g.1.degreeOf 0 = 0 := by
    have hdeg := congrArg (MvPolynomial.degreeOf 0) ha1
    rw [MvPolynomial.degreeOf_mul_eq ha1_ne hg_ne,
      MvPolynomial.degreeOf_X_of_ne (by decide : (0 : Fin 2) ≠ 1)] at hdeg
    omega
  have hd1 : g.1.degreeOf 1 = 0 := by
    have hdeg := congrArg (MvPolynomial.degreeOf 1) ha0
    rw [MvPolynomial.degreeOf_mul_eq ha0_ne hg_ne,
      MvPolynomial.degreeOf_X_of_ne (by decide : (1 : Fin 2) ≠ 0)] at hdeg
    omega
  have hdegs : g.1.degrees = 0 := Multiset.ext.mpr fun i ↦ by
    rw [← MvPolynomial.degreeOf_def, Multiset.count_zero]
    fin_cases i
    · exact hd0
    · exact hd1
  have htot : g.1.totalDegree = 0 :=
    Nat.eq_zero_of_le_zero (g.1.totalDegree_le_degrees_card.trans (by simp [hdegs]))
  have hgC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htot
  have hg_const : MvPolynomial.constantCoeff g.1 = 0 := by
    have hle : I ≤ RingHom.ker (MvPolynomial.constantCoeff (R := ℚ) (σ := Fin 2)) := by
      rw [Ideal.span_le]
      rintro _ (rfl | rfl)
      · exact MvPolynomial.constantCoeff_X ℚ 0
      · exact MvPolynomial.constantCoeff_X ℚ 1
    exact RingHom.mem_ker.mp (hle g.2)
  have hc0 : g.1.coeff 0 = 0 := by
    have h := congrArg MvPolynomial.constantCoeff hgC
    simpa [hg_const] using h.symm
  apply hg_ne
  rw [hgC, hc0, map_zero]

end Witnesses

end MvPolynomial

end PaperLib
