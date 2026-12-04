/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import PaperLib.Combinatorics.SymmetricFunction.HallLittlewood.KostkaFoulkes

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Brylinski–Kostant Filtrations, Graded Nilpotent Comparisons, and Kostka–Foulkes Polynomials

Under standard Lean axioms, we develop the Brylinski–Kostant filtration of an endomorphism `e`, its
Poincaré polynomials on finite-dimensional subspaces, the characteristic-zero comparison theorem
identifying the shifted degree filtration with the Brylinski–Kostant filtration on eigenspaces of
`e + h` when `e` is nilpotent of homogeneous degree `+2`, and reciprocal / squared-variable
Lusztig–Kostka–Foulkes polynomials built on `TauCeti.kostkaFoulkes`.

## Main definitions

* `PaperLib.LieAlgebra.brylinskiKostantFiltration`: the Brylinski–Kostant kernel filtration of an
  endomorphism `e`.
* `PaperLib.LieAlgebra.filtrationPoincarePoly`, `PaperLib.LieAlgebra.brylinskiKostantPoly`:
  Poincaré and Brylinski–Kostant `q`-multiplicity polynomials on subspaces.
* `PaperLib.LieAlgebra.gradingOp`, `PaperLib.LieAlgebra.degreeFiltration`,
  `PaperLib.LieAlgebra.expNilpotent`, `PaperLib.LieAlgebra.expNilpotentEquiv`: grading operator,
  degree filtration, and truncated nilpotent exponential automorphism.
* `PaperLib.LieAlgebra.reciprocalPoly`, `PaperLib.LieAlgebra.lusztigKostkaPoly`: degree-`d`
  reciprocal polynomials and Lusztig-shifted Kostka–Foulkes polynomials.
* `PaperLib.LieAlgebra.tripleGrading`, `PaperLib.LieAlgebra.sl2Grading`,
  `PaperLib.LieAlgebra.sl2Raising`, `PaperLib.LieAlgebra.deg1Grading`,
  `PaperLib.LieAlgebra.deg1Raising`: 3-dimensional graded nilpotent witness and degree-`+1`
  sharpness counterexample.

## Main results

* `PaperLib.LieAlgebra.brylinskiKostantFiltration_mono`,
  `PaperLib.LieAlgebra.brylinskiKostantFiltration_eq_top_of_pow_eq_zero`,
  `PaperLib.LieAlgebra.map_brylinskiKostantFiltration_le`,
  `PaperLib.LieAlgebra.brylinskiKostantFiltration_congr_comp`,
  `PaperLib.LieAlgebra.brylinskiKostantFiltration_congr_conj`: monotonicity, exhaustion, degree
  shift, and conjugation covariance of the Brylinski–Kostant filtration.
* `PaperLib.LieAlgebra.filtrationPoincarePoly_eq_of_eq_top`,
  `PaperLib.LieAlgebra.filtrationPoincarePoly_eval_one`,
  `PaperLib.LieAlgebra.brylinskiKostantPoly_eval_one`,
  `PaperLib.LieAlgebra.brylinskiKostantPoly_congr_conj`: stabilization, `q = 1` specialization, and
  conjugation invariance of filtration Poincaré polynomials.
* `PaperLib.LieAlgebra.expNilpotent_add`, `PaperLib.LieAlgebra.commutator_gradingOp_eq`,
  `PaperLib.LieAlgebra.expHalf_comp_add_gradingOp`,
  `PaperLib.LieAlgebra.ker_add_gradingOp_sub_eq_map`,
  `PaperLib.LieAlgebra.degreeFiltration_inf_eigenspace_eq_brylinskiKostant`,
  `PaperLib.LieAlgebra.finrank_degreeFiltration_inf_eigenspace_eq`,
  `PaperLib.LieAlgebra.filtrationPoincarePoly_degreeFiltration_eq_brylinskiKostantPoly`: graded
  nilpotent filtration comparison theorem and corollaries.
* `PaperLib.LieAlgebra.reciprocalPoly_eval_one`, `PaperLib.LieAlgebra.reciprocalPoly_comp_sq`,
  `PaperLib.LieAlgebra.lusztigKostkaPoly_eval_one`,
  `PaperLib.LieAlgebra.coeff_lusztigKostkaPoly_comp_sq_of_odd`: reciprocal polynomial identities
  and `q = 1` Kostka-number specialization.
* `PaperLib.LieAlgebra.sl2_degreeFiltration_inf_eigenspace_eq_brylinskiKostant`,
  `PaperLib.LieAlgebra.sl2_exists_mem_eigenspace_separating_filtration`,
  `PaperLib.LieAlgebra.deg1_expHalf_comp_add_gradingOp_ne`,
  `PaperLib.LieAlgebra.deg1_degreeFiltration_inf_eigenspace_ne_brylinskiKostant`: `sl₂(ℚ)` witness
  and degree-`+1` sharpness counterexamples.

## References

* R. K. Brylinski, *Limits of weight spaces, Lusztig's $q$-analogs, and fiberings of adjoint
  orbits*, J. Amer. Math. Soc. **2** (1989), no. 3, 517–533,
  `doi:10.1090/S0894-0347-1989-0984511-X`.
* R. W. Carter, *Lie Algebras of Finite and Affine Type*, Cambridge Studies in Advanced Mathematics
  **96**, Cambridge University Press, 2005, `doi:10.1017/CBO9780511614910`.

## Tags

Brylinski–Kostant filtration, Kostka–Foulkes polynomial, graded vector space, nilpotent operator
-/

public section

open Finset
open LinearMap (ker)
open Module (finrank)
open Polynomial (C X)
open scoped Polynomial

universe u v w

namespace PaperLib.LieAlgebra

/-! ### 1. The Brylinski–Kostant filtration -/

section BrylinskiKostantFiltration

variable {R : Type u} [Semiring R] {V : Type v} [AddCommMonoid V] [Module R V]

/-- The **Brylinski–Kostant filtration** of `e : Module.End R V`: `⊥` for `i < 0`,
and `ker (e ^ (i.toNat + 1))` for `i ≥ 0`. -/
def brylinskiKostantFiltration (e : Module.End R V) (i : ℤ) : Submodule R V :=
  if i < 0 then ⊥ else ker (e ^ (i.toNat + 1))

/-- Explicit unfolding of `brylinskiKostantFiltration`. -/
theorem brylinskiKostantFiltration_def (e : Module.End R V) (i : ℤ) :
    brylinskiKostantFiltration e i = if i < 0 then ⊥ else ker (e ^ (i.toNat + 1)) := (rfl)

@[simp, grind =]
theorem brylinskiKostantFiltration_of_neg (e : Module.End R V) {i : ℤ} (hi : i < 0) :
    brylinskiKostantFiltration e i = ⊥ := ite_eq_left hi

/-- For `0 ≤ i`, `brylinskiKostantFiltration e i` equals `ker (e ^ (i.toNat + 1))`. -/
theorem brylinskiKostantFiltration_of_nonneg (e : Module.End R V) {i : ℤ} (hi : 0 ≤ i) :
    brylinskiKostantFiltration e i = ker (e ^ (i.toNat + 1)) := ite_eq_right (not_lt.mpr hi)

@[simp, grind =]
theorem brylinskiKostantFiltration_natCast (e : Module.End R V) (n : ℕ) :
    brylinskiKostantFiltration e (n : ℤ) = ker (e ^ (n + 1)) := by
  rw [brylinskiKostantFiltration_of_nonneg e (Int.natCast_nonneg n), Int.toNat_natCast]

/-- Membership characterization for `brylinskiKostantFiltration e i` when `0 ≤ i`. -/
theorem mem_brylinskiKostantFiltration_of_nonneg {e : Module.End R V} {i : ℤ} (hi : 0 ≤ i)
    {v : V} : v ∈ brylinskiKostantFiltration e i ↔ (e ^ (i.toNat + 1)) v = 0 := by
  rw [brylinskiKostantFiltration_of_nonneg e hi, LinearMap.mem_ker]

/-- The Brylinski–Kostant filtration is increasing in `i : ℤ`. -/
theorem brylinskiKostantFiltration_mono (e : Module.End R V) :
    Monotone (brylinskiKostantFiltration e) := by
  intro i j hij; by_cases hi : i < 0
  · rw [brylinskiKostantFiltration_of_neg e hi]; exact bot_le
  · have hi0 : 0 ≤ i := not_lt.mp hi
    rw [brylinskiKostantFiltration_of_nonneg e hi0,
      brylinskiKostantFiltration_of_nonneg e (hi0.trans hij)]
    intro v hv; rw [LinearMap.mem_ker] at hv ⊢
    have hle : i.toNat + 1 ≤ j.toNat + 1 := Nat.add_le_add_right (Int.toNat_le_toNat hij) 1
    rw [← Nat.sub_add_cancel hle, pow_add, mul_apply_eq_comp, hv, map_zero]

/-- If `e ^ N = 0`, the Brylinski–Kostant filtration stabilizes at `⊤` for `(N : ℤ) ≤ i + 1`. -/
theorem brylinskiKostantFiltration_eq_top_of_pow_eq_zero {e : Module.End R V} {N : ℕ}
    (hN : e ^ N = 0) {i : ℤ} (hi : (N : ℤ) ≤ i + 1) : brylinskiKostantFiltration e i = ⊤ := by
  by_cases hi0 : i < 0
  · have hN0 : N = 0 := by omega
    subst hN0; rw [pow_zero] at hN; rw [brylinskiKostantFiltration_of_neg e hi0, eq_top_iff]
    intro v _; rw [show v = 0 by change (1 : Module.End R V) v = 0; rw [hN]; rfl]
    exact Submodule.zero_mem _
  · rw [brylinskiKostantFiltration_of_nonneg e (not_lt.mp hi0)]
    have hle : N ≤ i.toNat + 1 := by omega
    rw [show e ^ (i.toNat + 1) = 0 by rw [← Nat.sub_add_cancel hle, pow_add, hN, mul_zero],
      LinearMap.ker_zero]

/-- The operator `e` lowers the Brylinski–Kostant filtration degree by `1`. -/
theorem map_brylinskiKostantFiltration_le (e : Module.End R V) (i : ℤ) :
    (brylinskiKostantFiltration e i).map e ≤ brylinskiKostantFiltration e (i - 1) := by
  rintro _ ⟨v, hv, rfl⟩; change v ∈ brylinskiKostantFiltration e i at hv
  by_cases hi : i < 0
  · rw [brylinskiKostantFiltration_of_neg e hi] at hv
    rw [show v = 0 by simpa using hv, map_zero]; exact Submodule.zero_mem _
  · rw [mem_brylinskiKostantFiltration_of_nonneg (not_lt.mp hi)] at hv
    by_cases hi1 : i - 1 < 0
    · rw [show i.toNat = 0 by omega, zero_add, pow_one] at hv
      rw [brylinskiKostantFiltration_of_neg e hi1, hv]; exact Submodule.zero_mem _
    · rw [mem_brylinskiKostantFiltration_of_nonneg (not_lt.mp hi1),
        show (i - 1).toNat + 1 = i.toNat by omega, ← mul_apply_eq_comp, ← pow_succ]; exact hv

end BrylinskiKostantFiltration

section BrylinskiKostantComp

variable {R : Type u} [Semiring R] {V : Type v} {W : Type w}
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

private lemma linearEquiv_comp_pow (e : Module.End R V) (φ : V ≃ₗ[R] W) (k : ℕ) :
    ((φ : V →ₗ[R] W) ∘ₗ e ∘ₗ (φ.symm : W →ₗ[R] V)) ^ k =
      (φ : V →ₗ[R] W) ∘ₗ (e ^ k) ∘ₗ (φ.symm : W →ₗ[R] V) := by
  induction k with
  | zero => ext w; simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    ext w
    simp [mul_apply_eq_comp]

/-- Conjugating `e` by `φ : V ≃ₗ[R] W` over any semiring `R` transports the Brylinski–Kostant
filtration by `Submodule.map (φ : V →ₗ[R] W)`. -/
theorem brylinskiKostantFiltration_congr_comp (e : Module.End R V) (φ : V ≃ₗ[R] W) (i : ℤ) :
    brylinskiKostantFiltration ((φ : V →ₗ[R] W) ∘ₗ e ∘ₗ (φ.symm : W →ₗ[R] V)) i =
      (brylinskiKostantFiltration e i).map (φ : V →ₗ[R] W) := by
  by_cases hi : i < 0
  · simp [hi]
  · have hi0 : 0 ≤ i := not_lt.mp hi
    rw [brylinskiKostantFiltration_of_nonneg _ hi0, brylinskiKostantFiltration_of_nonneg _ hi0,
      linearEquiv_comp_pow]; ext w
    simp only [LinearMap.mem_ker, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      Submodule.mem_map]
    exact ⟨fun hw ↦ ⟨φ.symm w, φ.injective (by simpa only [map_zero] using hw),
      φ.apply_symm_apply w⟩, by rintro ⟨v, hv, rfl⟩; simp [hv]⟩

end BrylinskiKostantComp

section BrylinskiKostantConj

variable {R : Type u} [CommSemiring R] {V : Type v} {W : Type w}
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

/-- Conjugating `e` by `φ : V ≃ₗ[R] W` transports the Brylinski–Kostant filtration by `map φ`. -/
theorem brylinskiKostantFiltration_congr_conj (e : Module.End R V) (φ : V ≃ₗ[R] W) (i : ℤ) :
    brylinskiKostantFiltration (φ.conj e) i =
      (brylinskiKostantFiltration e i).map (φ : V →ₗ[R] W) := by
  simpa only [LinearEquiv.conj_apply, LinearMap.comp_assoc] using
    brylinskiKostantFiltration_congr_comp e φ i

end BrylinskiKostantConj

/-! ### 2. Graded `q`-weight multiplicity polynomials -/

section FiltrationPoincarePoly

variable {K : Type u} [Field K] {W : Type v} [AddCommGroup W] [Module K W]

/-- The **filtration Poincaré polynomial** of `F : ℕ → Submodule K W` truncated at `N` terms. -/
noncomputable def filtrationPoincarePoly (F : ℕ → Submodule K W) (N : ℕ) : Polynomial ℕ :=
  ∑ i ∈ range N, C (if i = 0 then finrank K (F 0)
    else finrank K (F i) - finrank K (F (i - 1))) * X ^ i

/-- Explicit unfolding of `filtrationPoincarePoly`. -/
theorem filtrationPoincarePoly_def (F : ℕ → Submodule K W) (N : ℕ) :
    filtrationPoincarePoly F N = ∑ i ∈ range N, C (if i = 0 then finrank K (F 0)
      else finrank K (F i) - finrank K (F (i - 1))) * X ^ i := (rfl)

@[simp, grind =]
theorem filtrationPoincarePoly_coeff (F : ℕ → Submodule K W) (N i : ℕ) :
    (filtrationPoincarePoly F N).coeff i = if i < N then (if i = 0 then finrank K (F 0)
      else finrank K (F i) - finrank K (F (i - 1))) else 0 := by
  rw [filtrationPoincarePoly_def]; change (Polynomial.lcoeff ℕ i) (∑ j ∈ range N, _) = _
  rw [map_sum]; simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  by_cases hi : i < N
  · rw [ite_eq_left hi, sum_eq_single i (fun _ _ hji ↦ ite_eq_right (Ne.symm hji))
      (fun h ↦ absurd (mem_range.mpr hi) h)]; simp
  · rw [ite_eq_right hi]
    exact sum_eq_zero fun j hj ↦ ite_eq_right (by have := mem_range.mp hj; omega)

/-- Once a monotone filtration reaches `⊤` at step `k`, `filtrationPoincarePoly` stabilizes. -/
theorem filtrationPoincarePoly_eq_of_eq_top {F : ℕ → Submodule K W} (hF : Monotone F)
    {k N M : ℕ} (hk : F k = ⊤) (hN : k < N) (hM : k < M) :
    filtrationPoincarePoly F N = filtrationPoincarePoly F M := by
  ext i; rw [filtrationPoincarePoly_coeff, filtrationPoincarePoly_coeff]
  by_cases hik : i ≤ k
  · rw [ite_eq_left (lt_of_le_of_lt hik hN), ite_eq_left (lt_of_le_of_lt hik hM)]
  · have h1 : F i = ⊤ := top_unique (hk ▸ hF (by omega))
    have h0 : F (i - 1) = ⊤ := top_unique (hk ▸ hF (by omega))
    rw [ite_eq_right (by omega : i ≠ 0), h1, h0, Nat.sub_self, ite_self, ite_self]

/-- Telescoping evaluation of `filtrationPoincarePoly` at `1` equals `finrank K (F n)`. -/
theorem filtrationPoincarePoly_eval_one_succ [Module.Finite K W]
    {F : ℕ → Submodule K W} (hF : Monotone F) (n : ℕ) :
    (filtrationPoincarePoly F (n + 1)).eval 1 = finrank K (F n) := by
  induction n with
  | zero => simp [filtrationPoincarePoly_def]
  | succ n ih =>
    rw [filtrationPoincarePoly_def, sum_range_succ, Polynomial.eval_add,
      ← filtrationPoincarePoly_def, ih]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
    exact Nat.add_sub_of_le (Submodule.finrank_mono (hF (Nat.le_succ n)))

/-- Specialization at `1` of an exhaustive filtration's Poincaré polynomial is `finrank K W`. -/
theorem filtrationPoincarePoly_eval_one [Module.Finite K W]
    {F : ℕ → Submodule K W} (hF : Monotone F) {N : ℕ} (hN : 0 < N) (htop : F (N - 1) = ⊤) :
    (filtrationPoincarePoly F N).eval 1 = finrank K W := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [filtrationPoincarePoly_eval_one_succ hF n, show n + 1 - 1 = n by omega] at *
  rw [htop, finrank_top]

/-- The **Brylinski–Kostant `q`-multiplicity polynomial** of `W ≤ V` with respect to `e`. -/
noncomputable def brylinskiKostantPoly {V : Type v} [AddCommGroup V] [Module K V]
    (e : Module.End K V) (W : Submodule K V) (N : ℕ) : Polynomial ℕ :=
  filtrationPoincarePoly (fun i : ℕ ↦ (brylinskiKostantFiltration e i).comap W.subtype) N

/-- Explicit unfolding of `brylinskiKostantPoly`. -/
theorem brylinskiKostantPoly_def {V : Type v} [AddCommGroup V] [Module K V]
    (e : Module.End K V) (W : Submodule K V) (N : ℕ) :
    brylinskiKostantPoly e W N =
      filtrationPoincarePoly (fun i : ℕ ↦ (brylinskiKostantFiltration e i).comap W.subtype) N :=
  (rfl)

private lemma finrank_comap_subtype_eq_inf {V : Type v} [AddCommGroup V] [Module K V]
    (S W : Submodule K V) : finrank K (S.comap W.subtype) = finrank K ↥(S ⊓ W) := by
  have heq : (S.comap W.subtype).map W.subtype = S ⊓ W := by
    ext v; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
      Submodule.mem_inf]
    exact ⟨by rintro ⟨⟨w, hw⟩, hws, rfl⟩; exact ⟨hws, hw⟩, fun ⟨hvs, hvw⟩ ↦ ⟨⟨v, hvw⟩, hvs, rfl⟩⟩
  rw [← heq]
  exact ((S.comap W.subtype).equivMapOfInjective W.subtype W.injective_subtype).finrank_eq

/-- Coefficient formula for `brylinskiKostantPoly e W N`. -/
theorem brylinskiKostantPoly_coeff {V : Type v} [AddCommGroup V] [Module K V]
    (e : Module.End K V) (W : Submodule K V) (N i : ℕ) :
    (brylinskiKostantPoly e W N).coeff i = if i < N then (if i = 0 then
      finrank K ↥(brylinskiKostantFiltration e 0 ⊓ W) else
      finrank K ↥(brylinskiKostantFiltration e i ⊓ W) -
        finrank K ↥(brylinskiKostantFiltration e (i - 1 : ℕ) ⊓ W)) else 0 := by
  rw [brylinskiKostantPoly_def, filtrationPoincarePoly_coeff]
  simp only [finrank_comap_subtype_eq_inf, Int.ofNat_zero]

/-- Once `e ^ k = 0` with `0 < k ≤ N, M`, `brylinskiKostantPoly e W N` stabilizes. -/
theorem brylinskiKostantPoly_eq_of_pow_eq_zero {V : Type v} [AddCommGroup V] [Module K V]
    {e : Module.End K V} {k N M : ℕ} (hk : e ^ k = 0) (hk0 : 0 < k) (hN : k ≤ N) (hM : k ≤ M)
    (W : Submodule K V) : brylinskiKostantPoly e W N = brylinskiKostantPoly e W M := by
  refine filtrationPoincarePoly_eq_of_eq_top
    (fun _ _ hij ↦ Submodule.comap_mono (brylinskiKostantFiltration_mono e (Int.ofNat_le.mpr hij)))
    (k := k - 1) ?_ (by omega) (by omega)
  rw [brylinskiKostantFiltration_eq_top_of_pow_eq_zero hk (by omega), Submodule.comap_top]

/-- Evaluation at `1` of `brylinskiKostantPoly e W N` equals `finrank K W` when `e ^ N = 0`. -/
theorem brylinskiKostantPoly_eval_one {V : Type v} [AddCommGroup V] [Module K V]
    {e : Module.End K V} {N : ℕ} (hN : 0 < N) (he : e ^ N = 0) (W : Submodule K V)
    [Module.Finite K W] : (brylinskiKostantPoly e W N).eval 1 = finrank K W := by
  refine filtrationPoincarePoly_eval_one
    (fun _ _ hij ↦ Submodule.comap_mono (brylinskiKostantFiltration_mono e (Int.ofNat_le.mpr hij)))
    hN ?_
  rw [brylinskiKostantFiltration_eq_top_of_pow_eq_zero he (by omega), Submodule.comap_top]

/-- Conjugation invariance of `brylinskiKostantPoly` under linear equivalences. -/
theorem brylinskiKostantPoly_congr_conj {V : Type v} {V' : Type w}
    [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
    (e : Module.End K V) (φ : V ≃ₗ[K] V') (W : Submodule K V) (N : ℕ) :
    brylinskiKostantPoly (φ.conj e) (W.map (φ : V →ₗ[K] V')) N = brylinskiKostantPoly e W N := by
  ext i; rw [brylinskiKostantPoly_coeff, brylinskiKostantPoly_coeff]
  have hfin (n : ℤ) : finrank K ↥(brylinskiKostantFiltration (φ.conj e) n ⊓ W.map (φ : V →ₗ[K] V'))
      = finrank K ↥(brylinskiKostantFiltration e n ⊓ W) := by
    rw [brylinskiKostantFiltration_congr_conj, ← Submodule.map_inf (f := (φ : V →ₗ[K] V'))
      φ.injective]
    exact ((brylinskiKostantFiltration e n ⊓ W).equivMapOfInjective
      (φ : V →ₗ[K] V') φ.injective).finrank_eq.symm
  simp only [hfin]

end FiltrationPoincarePoly

/-! ### 3. Graded nilpotent filtration comparison -/

section GradedNilpotentComparison

section GradingOp

variable {R : Type u} [CommRing R] {V : Type v} [AddCommGroup V] [Module R V]

/-- The **grading operator** of a `ℤ`-grading `𝒜`, acting as `(m : R) • x` on `x ∈ 𝒜 m`. -/
def gradingOp (𝒜 : ℤ → Submodule R V) [DirectSum.Decomposition 𝒜] : Module.End R V :=
  (DirectSum.toModule R ℤ V fun m ↦ (m : R) • (𝒜 m).subtype).comp
    (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap

/-- Explicit unfolding of `gradingOp`. -/
theorem gradingOp_def (𝒜 : ℤ → Submodule R V) [DirectSum.Decomposition 𝒜] :
    gradingOp 𝒜 = (DirectSum.toModule R ℤ V fun m ↦ (m : R) • (𝒜 m).subtype).comp
      (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap := (rfl)

/-- On a homogeneous element `x ∈ 𝒜 m`, `gradingOp 𝒜` acts as scalar multiplication by `m`. -/
theorem gradingOp_apply_of_mem (𝒜 : ℤ → Submodule R V) [DirectSum.Decomposition 𝒜]
    {m : ℤ} {x : V} (hx : x ∈ 𝒜 m) : gradingOp 𝒜 x = (m : R) • x := by
  change DirectSum.toModule R ℤ V (fun i ↦ (i : R) • (𝒜 i).subtype)
    (DirectSum.decomposeLinearEquiv 𝒜 (⟨x, hx⟩ : 𝒜 m)) = (m : R) • x
  rw [DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.toModule_lof]; rfl

private lemma decompose_gradingOp (𝒜 : ℤ → Submodule R V) [DirectSum.Decomposition 𝒜]
    (x : V) (j : ℤ) :
    (DirectSum.decompose 𝒜 (gradingOp 𝒜 x) j : V) = (j : R) • (DirectSum.decompose 𝒜 x j : V) := by
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous m =>
    rename_i i
    simp only [gradingOp_apply_of_mem 𝒜 m.2]
    by_cases hij : i = j
    · subst hij
      rw [DirectSum.decompose_of_mem_same 𝒜 (Submodule.smul_mem _ _ m.2),
        DirectSum.decompose_of_mem_same 𝒜 m.2]
    · rw [DirectSum.decompose_of_mem_ne 𝒜 (Submodule.smul_mem _ _ m.2) hij,
        DirectSum.decompose_of_mem_ne 𝒜 m.2 hij, smul_zero]
  | add x y hx hy => simp [map_add, hx, hy, smul_add]

/-- The **degree filtration** `F_k V = ⨁_{j ≤ k} 𝒜_j` associated to a `ℤ`-grading `𝒜`. -/
def degreeFiltration (𝒜 : ℤ → Submodule R V) (k : ℤ) : Submodule R V :=
  ⨆ (j : ℤ) (_ : j ≤ k), 𝒜 j

/-- Explicit unfolding of `degreeFiltration`. -/
theorem degreeFiltration_def (𝒜 : ℤ → Submodule R V) (k : ℤ) :
    degreeFiltration 𝒜 k = ⨆ (j : ℤ) (_ : j ≤ k), 𝒜 j := (rfl)

/-- Each homogeneous summand `𝒜 j` with `j ≤ k` is contained in `degreeFiltration 𝒜 k`. -/
theorem le_degreeFiltration (𝒜 : ℤ → Submodule R V) {j k : ℤ} (hjk : j ≤ k) :
    𝒜 j ≤ degreeFiltration 𝒜 k := le_iSup₂_of_le j hjk le_rfl

/-- The degree filtration `degreeFiltration 𝒜` is monotone in the cutoff `k : ℤ`. -/
theorem degreeFiltration_mono (𝒜 : ℤ → Submodule R V) : Monotone (degreeFiltration 𝒜) :=
  fun _ _ hkl ↦ iSup₂_le fun _ hjk ↦ le_degreeFiltration 𝒜 (hjk.trans hkl)

/-- Membership in `degreeFiltration 𝒜 k` holds iff all homogeneous components above `k` vanish. -/
theorem mem_degreeFiltration_iff (𝒜 : ℤ → Submodule R V) [DirectSum.Decomposition 𝒜]
    {k : ℤ} {x : V} :
    x ∈ degreeFiltration 𝒜 k ↔ ∀ j : ℤ, k < j → (DirectSum.decompose 𝒜 x j : V) = 0 := by
  classical
  refine ⟨fun hx ↦ Submodule.iSup_induction (p := fun j : ℤ ↦ ⨆ (_ : j ≤ k), 𝒜 j)
      (motive := fun y ↦ ∀ j : ℤ, k < j → (DirectSum.decompose 𝒜 y j : V) = 0) hx
      (fun m _ hy j hj ↦ Submodule.iSup_induction (p := fun (_ : m ≤ k) ↦ 𝒜 m)
        (motive := fun z ↦ (DirectSum.decompose 𝒜 z j : V) = 0) hy
        (fun hmk _ hz ↦ DirectSum.decompose_of_mem_ne 𝒜 hz (by omega))
        (by simp) (fun _ _ hy' hz' ↦ by simp [hy', hz']))
      (fun _ _ ↦ by simp) (fun _ _ hy hz j hj ↦ by simp [hy j hj, hz j hj]), fun h ↦ ?_⟩
  rw [← DirectSum.sum_support_decompose 𝒜 x]; refine Submodule.sum_mem _ fun j hj ↦ ?_
  have hne : (DirectSum.decompose 𝒜 x j : V) ≠ 0 := fun h0 ↦
    (DFinsupp.mem_support_toFun _ _).mp hj (Subtype.ext h0)
  exact le_degreeFiltration 𝒜 (not_lt.mp fun hkj ↦ hne (h j hkj)) (DirectSum.decompose 𝒜 x j).2

/-- If `e` is homogeneous of degree `+2` for `𝒜`, then `[gradingOp 𝒜, e] = 2 • e`. -/
theorem commutator_gradingOp_eq (𝒜 : ℤ → Submodule R V) [DirectSum.Decomposition 𝒜]
    {e : Module.End R V} (hdeg : ∀ m : ℤ, ∀ x ∈ 𝒜 m, e x ∈ 𝒜 (m + 2)) :
    gradingOp 𝒜 * e - e * gradingOp 𝒜 = (2 : R) • e := by
  refine DirectSum.decompose_lhom_ext 𝒜 fun m ↦ ?_; ext ⟨x, hx⟩
  simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.sub_apply,
    mul_apply_eq_comp, LinearMap.smul_apply, gradingOp_apply_of_mem 𝒜 hx,
    gradingOp_apply_of_mem 𝒜 (hdeg m x hx), map_smul]
  push_cast; rw [add_smul, add_sub_cancel_left]

private lemma gradingOp_mul_pow_eq (𝒜 : ℤ → Submodule R V) [DirectSum.Decomposition 𝒜]
    {e : Module.End R V} (hdeg : ∀ m : ℤ, ∀ x ∈ 𝒜 m, e x ∈ 𝒜 (m + 2)) (r : ℕ) :
    gradingOp 𝒜 * e ^ r = e ^ r * gradingOp 𝒜 + (2 * (r : R)) • e ^ r := by
  have h1 := eq_add_of_sub_eq' (commutator_gradingOp_eq 𝒜 hdeg)
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ← mul_assoc, ih, add_mul, mul_assoc, smul_mul_assoc, h1, ← pow_succ,
      mul_add, ← mul_assoc, ← pow_succ, mul_smul_comm, ← pow_succ, add_assoc, ← add_smul]
    congr 2; push_cast; ring

private lemma pow_apply_mem_grading {e : Module.End R V} {𝒜 : ℤ → Submodule R V}
    (hdeg : ∀ m : ℤ, ∀ x ∈ 𝒜 m, e x ∈ 𝒜 (m + 2)) :
    ∀ (r : ℕ) {m : ℤ} {x : V}, x ∈ 𝒜 m → (e ^ r) x ∈ 𝒜 (m + 2 * (r : ℤ))
  | 0, _, _, hx => by simpa using hx
  | r + 1, m, x, hx => by
    rw [pow_succ', mul_apply_eq_comp]
    have h1 := hdeg (m + 2 * (r : ℤ)) _ (pow_apply_mem_grading hdeg r hx)
    rwa [show m + 2 * (r : ℤ) + 2 = m + 2 * ((r + 1 : ℕ) : ℤ) by push_cast; ring] at h1

end GradingOp

section ExpNilpotent

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]

/-- Truncated exponential `exp (c • e) = ∑_{r < N} (c^r / r!) • e^r` of `e : Module.End K V`. -/
def expNilpotent (c : K) (e : Module.End K V) (N : ℕ) : Module.End K V :=
  ∑ r ∈ range N, (c ^ r / (r.factorial : K)) • (e ^ r)

/-- Explicit unfolding of `expNilpotent`. -/
theorem expNilpotent_def (c : K) (e : Module.End K V) (N : ℕ) :
    expNilpotent c e N = ∑ r ∈ range N, (c ^ r / (r.factorial : K)) • (e ^ r) := (rfl)

@[simp]
theorem expNilpotent_zero_of_pos (e : Module.End K V) {N : ℕ} (hN : 0 < N) :
    expNilpotent (0 : K) e N = 1 := by
  rw [expNilpotent_def, sum_eq_single 0 (fun _ _ hr ↦ by simp [zero_pow hr])
    (fun h ↦ absurd (mem_range.mpr hN) h)]; simp

/-- Evaluating `expNilpotent` at `c = 0` gives `1` whenever `e ^ N = 0`. -/
theorem expNilpotent_zero {e : Module.End K V} {N : ℕ} (hN : e ^ N = 0) :
    expNilpotent (0 : K) e N = 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · rw [pow_zero] at hN; simp [expNilpotent_def, hN]
  · exact expNilpotent_zero_of_pos e hpos

/-- `expNilpotent c e N` commutes with every power `e ^ k`. -/
theorem expNilpotent_commute_pow (c : K) (e : Module.End K V) (N k : ℕ) :
    Commute (expNilpotent c e N) (e ^ k) :=
  Commute.sum_left _ _ _ fun r _ ↦ ((Commute.refl e).pow_pow r k).smul_left _

private lemma decompose_expNilpotent_of_mem (𝒜 : ℤ → Submodule K V) [DirectSum.Decomposition 𝒜]
    {e : Module.End K V} (hdeg : ∀ m : ℤ, ∀ x ∈ 𝒜 m, e x ∈ 𝒜 (m + 2))
    (c : K) (N : ℕ) {m : ℤ} {x : V} (hx : x ∈ 𝒜 m) (j : ℤ) :
    (DirectSum.decompose 𝒜 (expNilpotent c e N x) j : V) = ∑ r ∈ range N,
      if j = m + 2 * (r : ℤ) then (c ^ r / (r.factorial : K)) • (e ^ r) x else 0 := by
  rw [expNilpotent_def, LinearMap.sum_apply, DirectSum.decompose_sum]
  simp only [DirectSum.sum_apply, Submodule.coe_sum, LinearMap.smul_apply]
  refine sum_congr rfl fun r _ ↦ ?_
  have hmem := Submodule.smul_mem _ (c ^ r / (r.factorial : K)) (pow_apply_mem_grading hdeg r hx)
  by_cases hj : j = m + 2 * (r : ℤ)
  · rw [ite_eq_left hj, hj]; exact DirectSum.decompose_of_mem_same 𝒜 hmem
  · rw [ite_eq_right hj]; exact DirectSum.decompose_of_mem_ne 𝒜 hmem (Ne.symm hj)

variable [CharZero K]

private lemma sum_antidiagonal_div_factorial (a b : K) (k : ℕ) :
    (∑ p ∈ antidiagonal k, (a ^ p.1 / (p.1.factorial : K)) * (b ^ p.2 / (p.2.factorial : K))) =
      (a + b) ^ k / (k.factorial : K) := by
  have hk0 : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [eq_div_iff hk0, sum_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun r s ↦ (a ^ r / (r.factorial : K)) * (b ^ s / (s.factorial : K)) * (k.factorial : K)),
    add_pow]
  refine sum_congr rfl fun r hr ↦ ?_
  have hrk : r ≤ k := Nat.le_of_lt_succ (mem_range.mp hr)
  have hfac : (k.factorial : K) = (k.choose r : K) * (r.factorial : K) * ((k - r).factorial : K) :=
    by exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hrk).symm
  rw [hfac]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - r))]

/-- Multiplicative exponential law `exp(a e) * exp(b e) = exp((a + b) e)` when `e ^ N = 0`. -/
theorem expNilpotent_add {e : Module.End K V} {N : ℕ} (hN : e ^ N = 0) (a b : K) :
    expNilpotent a e N * expNilpotent b e N = expNilpotent (a + b) e N := by
  rw [expNilpotent_def, expNilpotent_def, expNilpotent_def, sum_mul_sum, ← sum_product']
  have hfilt : (∑ x ∈ range N ×ˢ range N, ((a ^ x.1 / (x.1.factorial : K)) • e ^ x.1) *
      ((b ^ x.2 / (x.2.factorial : K)) • e ^ x.2)) =
      ∑ x ∈ (range N ×ˢ range N).filter (fun p ↦ p.1 + p.2 < N),
        ((a ^ x.1 / (x.1.factorial : K)) • e ^ x.1) *
          ((b ^ x.2 / (x.2.factorial : K)) • e ^ x.2) := by
    symm; refine sum_subset (filter_subset _ _) fun p hp hp' ↦ ?_
    have hge : N ≤ p.1 + p.2 := by simp only [mem_filter, not_and, not_lt] at hp'; exact hp' hp
    rw [smul_mul_smul_comm, ← pow_add,
      show e ^ (p.1 + p.2) = 0 by rw [← Nat.sub_add_cancel hge, pow_add, hN, mul_zero], smul_zero]
  rw [hfilt]
  have hbij : (∑ x ∈ (range N ×ˢ range N).filter (fun p ↦ p.1 + p.2 < N),
      ((a ^ x.1 / (x.1.factorial : K)) • e ^ x.1) *
        ((b ^ x.2 / (x.2.factorial : K)) • e ^ x.2)) =
      ∑ k ∈ range N, ∑ p ∈ antidiagonal k,
          ((a ^ p.1 / (p.1.factorial : K)) * (b ^ p.2 / (p.2.factorial : K))) • e ^ k := by
    rw [sum_sigma']; symm; refine sum_nbij (fun x ↦ x.2) ?_ ?_ ?_ ?_
    · intro x hx; simp only [mem_sigma, mem_range, mem_antidiagonal] at hx
      simp only [mem_filter, mem_product, mem_range]; omega
    · intro x hx y hy hxy; dsimp only at hxy
      simp only [mem_coe, mem_sigma, mem_range, mem_antidiagonal] at hx hy
      exact Sigma.ext (by rw [← hx.2, ← hy.2, hxy]) (heq_of_eq hxy)
    · intro p hp; simp only [mem_coe, mem_filter, mem_product, mem_range] at hp
      exact ⟨⟨p.1 + p.2, p⟩, mem_coe.mpr (mem_sigma.mpr ⟨mem_range.mpr hp.2,
        mem_antidiagonal.mpr rfl⟩), rfl⟩
    · intro x hx; simp only [mem_sigma, mem_range, mem_antidiagonal] at hx
      rw [smul_mul_smul_comm, ← pow_add, hx.2]
  rw [hbij]; exact sum_congr rfl fun k _ ↦ by rw [← sum_smul, sum_antidiagonal_div_factorial]

@[simp]
theorem expNilpotent_mul_neg {e : Module.End K V} {N : ℕ} (hN : e ^ N = 0) (c : K) :
    expNilpotent c e N * expNilpotent (-c) e N = 1 := by
  rw [expNilpotent_add hN, add_neg_cancel, expNilpotent_zero hN]

@[simp]
theorem expNilpotent_neg_mul {e : Module.End K V} {N : ℕ} (hN : e ^ N = 0) (c : K) :
    expNilpotent (-c) e N * expNilpotent c e N = 1 := by
  rw [expNilpotent_add hN, neg_add_cancel, expNilpotent_zero hN]

/-- `expNilpotent c e N` bundled as a linear automorphism of `V` when `e ^ N = 0`. -/
def expNilpotentEquiv (c : K) {e : Module.End K V} {N : ℕ} (hN : e ^ N = 0) : V ≃ₗ[K] V :=
  LinearEquiv.ofLinearMap (expNilpotent c e N) (expNilpotent (-c) e N)
    (expNilpotent_mul_neg hN c) (expNilpotent_neg_mul hN c)

@[simp]
theorem expNilpotentEquiv_apply (c : K) {e : Module.End K V} {N : ℕ} (hN : e ^ N = 0)
    (v : V) : expNilpotentEquiv c hN v = expNilpotent c e N v := (rfl)

@[simp]
theorem expNilpotentEquiv_symm_apply (c : K) {e : Module.End K V} {N : ℕ} (hN : e ^ N = 0)
    (v : V) : (expNilpotentEquiv c hN).symm v = expNilpotent (-c) e N v := (rfl)

@[simp]
theorem expNilpotentEquiv_toLinearMap (c : K) {e : Module.End K V} {N : ℕ}
    (hN : e ^ N = 0) : (expNilpotentEquiv c hN : V →ₗ[K] V) = expNilpotent c e N := (rfl)

/-- **Conjugation identity**: for nilpotent `e` of degree `+2`,
`exp(e / 2) * (e + gradingOp 𝒜) = gradingOp 𝒜 * exp(e / 2)`. -/
theorem expHalf_comp_add_gradingOp (𝒜 : ℤ → Submodule K V) [DirectSum.Decomposition 𝒜]
    {e : Module.End K V} {N : ℕ} (hN : e ^ N = 0)
    (hdeg : ∀ m : ℤ, ∀ x ∈ 𝒜 m, e x ∈ 𝒜 (m + 2)) :
    expNilpotent (1 / 2 : K) e N * (e + gradingOp 𝒜) =
      gradingOp 𝒜 * expNilpotent (1 / 2 : K) e N := by
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · simp [expNilpotent_def]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hcomm : gradingOp 𝒜 * expNilpotent (1 / 2 : K) e (n + 1) -
        expNilpotent (1 / 2 : K) e (n + 1) * gradingOp 𝒜 =
          expNilpotent (1 / 2 : K) e (n + 1) * e := by
      rw [expNilpotent_def, mul_sum, sum_mul, ← sum_sub_distrib,
        sum_congr rfl fun r _ ↦ by
          rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, gradingOp_mul_pow_eq 𝒜 hdeg r,
            add_sub_cancel_left, smul_smul],
        sum_range_succ', Nat.cast_zero, mul_zero, mul_zero, zero_smul, add_zero, sum_mul,
        sum_range_succ, show (((1 / 2 : K) ^ n / (n.factorial : K)) • e ^ n) * e = 0 by
          rw [smul_mul_assoc, ← pow_succ, hN, smul_zero], add_zero]
      refine sum_congr rfl fun s _ ↦ ?_; rw [smul_mul_assoc, ← pow_succ]; congr 1
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero s),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s), two_ne_zero]
    rw [mul_add]; exact (eq_add_of_sub_eq hcomm).symm

/-- In characteristic zero, the `m`-eigenspace of `gradingOp 𝒜` is precisely `𝒜 m`. -/
theorem ker_gradingOp_sub_eq (𝒜 : ℤ → Submodule K V) [DirectSum.Decomposition 𝒜] (m : ℤ) :
    ker (gradingOp 𝒜 - (m : K) • (1 : Module.End K V)) = 𝒜 m := by
  classical
  ext x; rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
  refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [gradingOp_apply_of_mem 𝒜 hx, sub_self]⟩
  rw [← DirectSum.sum_support_decompose 𝒜 x]; refine Submodule.sum_mem _ fun j _ ↦ ?_
  by_cases hjm : j = m
  · subst hjm; exact (DirectSum.decompose 𝒜 x j).2
  · have h0 : ((j : K) - (m : K)) • (DirectSum.decompose 𝒜 x j : V) = 0 := by
      have hdec := congrArg (fun y ↦ (DirectSum.decompose 𝒜 y j : V)) hx
      simpa [decompose_gradingOp, DirectSum.smul_apply, sub_smul] using hdec
    have hne : (j : K) - (m : K) ≠ 0 := fun h ↦ hjm (Int.cast_injective (sub_eq_zero.mp h))
    rw [(smul_eq_zero.mp h0).resolve_left hne]; exact Submodule.zero_mem _

/-- The `m`-eigenspace of `e + gradingOp 𝒜` is the image of `𝒜 m` under `exp(-e / 2)`. -/
theorem ker_add_gradingOp_sub_eq_map (𝒜 : ℤ → Submodule K V) [DirectSum.Decomposition 𝒜]
    {e : Module.End K V} {N : ℕ} (hN : e ^ N = 0)
    (hdeg : ∀ m : ℤ, ∀ x ∈ 𝒜 m, e x ∈ 𝒜 (m + 2)) (m : ℤ) :
    ker (e + gradingOp 𝒜 - (m : K) • (1 : Module.End K V)) =
      (𝒜 m).map (expNilpotent (-(1 / 2 : K)) e N) := by
  have hconj : expNilpotent (1 / 2 : K) e N * (e + gradingOp 𝒜 - (m : K) • 1) =
      (gradingOp 𝒜 - (m : K) • 1) * expNilpotent (1 / 2 : K) e N := by
    rw [mul_sub, sub_mul, expHalf_comp_add_gradingOp 𝒜 hN hdeg, mul_smul_comm, smul_mul_assoc,
      mul_one, one_mul]
  ext v; simp only [LinearMap.mem_ker, Submodule.mem_map]
  refine ⟨fun hv ↦ ⟨expNilpotent (1 / 2 : K) e N v, ?_, ?_⟩, ?_⟩
  · rw [← ker_gradingOp_sub_eq 𝒜 m, LinearMap.mem_ker, ← mul_apply_eq_comp, ← hconj,
      mul_apply_eq_comp, hv, map_zero]
  · rw [← mul_apply_eq_comp, expNilpotent_neg_mul hN, one_apply_eq_self]
  · rintro ⟨x, hx, rfl⟩
    refine (expNilpotentEquiv (1 / 2 : K) hN).injective ?_
    simp only [expNilpotentEquiv_apply, map_zero]
    rw [← mul_apply_eq_comp, hconj, mul_apply_eq_comp,
      ← mul_apply_eq_comp (expNilpotent (1 / 2 : K) e N), expNilpotent_mul_neg hN,
      one_apply_eq_self]
    exact LinearMap.mem_ker.mp ((ker_gradingOp_sub_eq 𝒜 m).symm ▸ hx)

/-- **Graded Nilpotent Filtration Comparison Theorem**: for a `ℤ`-graded vector space `V` over a
characteristic-zero field and a nilpotent operator `e` of homogeneous degree `+2`, the shifted
degree filtration agrees with the Brylinski–Kostant filtration on `ker (e + gradingOp 𝒜 - m • 1)`
for all `m, i : ℤ`. -/
theorem degreeFiltration_inf_eigenspace_eq_brylinskiKostant
    (𝒜 : ℤ → Submodule K V) [DirectSum.Decomposition 𝒜]
    {e : Module.End K V} {N : ℕ} (hN : e ^ N = 0)
    (hdeg : ∀ m : ℤ, ∀ x ∈ 𝒜 m, e x ∈ 𝒜 (m + 2)) (m i : ℤ) :
    degreeFiltration 𝒜 (2 * i + m) ⊓ ker (e + gradingOp 𝒜 - (m : K) • (1 : Module.End K V)) =
      brylinskiKostantFiltration e i ⊓ ker (e + gradingOp 𝒜 - (m : K) • (1 : Module.End K V)) := by
  ext v; simp only [Submodule.mem_inf]; refine and_congr_left fun hv ↦ ?_
  rw [ker_add_gradingOp_sub_eq_map 𝒜 hN hdeg m, Submodule.mem_map] at hv
  rcases hv with ⟨x, hx, rfl⟩
  have hcoeff_ne : ∀ r : ℕ, (-(1 / 2 : K)) ^ r / (r.factorial : K) ≠ 0 := fun r ↦
    div_ne_zero (pow_ne_zero r (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))
  have hdeg_iff : expNilpotent (-(1 / 2 : K)) e N x ∈ degreeFiltration 𝒜 (2 * i + m) ↔
      ∀ r : ℕ, i < (r : ℤ) → (e ^ r) x = 0 := by
    rw [mem_degreeFiltration_iff 𝒜]; refine ⟨fun h r hir ↦ ?_, fun h j hj ↦ ?_⟩
    · by_cases hrN : r < N
      · have hj := h (m + 2 * (r : ℤ)) (by omega)
        rw [decompose_expNilpotent_of_mem 𝒜 hdeg _ N hx,
          sum_eq_single r (fun _ _ hsr ↦ ite_eq_right (by omega))
            (fun hm ↦ absurd (mem_range.mpr hrN) hm), ite_eq_left rfl] at hj
        exact (smul_eq_zero.mp hj).resolve_left (hcoeff_ne r)
      · have hle : N ≤ r := not_lt.mp hrN
        rw [show e ^ r = 0 by rw [← Nat.sub_add_cancel hle, pow_add, hN, mul_zero],
          LinearMap.zero_apply]
    · rw [decompose_expNilpotent_of_mem 𝒜 hdeg _ N hx]
      refine sum_eq_zero fun r _ ↦ ?_; split_ifs with hjr
      · rw [h r (by omega), smul_zero]
      · rfl
  have hinj (w : V) : expNilpotent (-(1 / 2 : K)) e N w = 0 ↔ w = 0 :=
    ⟨fun h0 ↦ (expNilpotentEquiv (-(1 / 2 : K)) hN).injective (by simpa using h0),
      fun h0 ↦ by rw [h0, map_zero]⟩
  rw [hdeg_iff]; by_cases hi : i < 0
  · rw [brylinskiKostantFiltration_of_neg e hi]
    exact ⟨fun h ↦ by rw [show x = 0 by simpa using h 0 (by omega), map_zero]; exact
      Submodule.zero_mem _, fun hv0 r _ ↦ by
        rw [(hinj x).mp (by simpa using hv0), map_zero]⟩
  · rw [mem_brylinskiKostantFiltration_of_nonneg (not_lt.mp hi),
      show (e ^ (i.toNat + 1)) (expNilpotent (-(1 / 2 : K)) e N x) =
        expNilpotent (-(1 / 2 : K)) e N ((e ^ (i.toNat + 1)) x) by
          rw [← mul_apply_eq_comp, ← (expNilpotent_commute_pow _ e N (i.toNat + 1)).eq,
            mul_apply_eq_comp], hinj]
    exact ⟨fun h ↦ h (i.toNat + 1) (by omega), fun h r hir ↦ by
      have hle : i.toNat + 1 ≤ r := by omega
      rw [← Nat.sub_add_cancel hle, pow_add, mul_apply_eq_comp, h, map_zero]⟩

/-- Dimension equality between the shifted degree filtration and the Brylinski–Kostant filtration
on every eigenspace `ker (e + gradingOp 𝒜 - m • 1)`. -/
theorem finrank_degreeFiltration_inf_eigenspace_eq
    (𝒜 : ℤ → Submodule K V) [DirectSum.Decomposition 𝒜]
    {e : Module.End K V} {N : ℕ} (hN : e ^ N = 0)
    (hdeg : ∀ m : ℤ, ∀ x ∈ 𝒜 m, e x ∈ 𝒜 (m + 2)) (m i : ℤ) :
    finrank K ↥(degreeFiltration 𝒜 (2 * i + m) ⊓
        ker (e + gradingOp 𝒜 - (m : K) • (1 : Module.End K V))) =
      finrank K ↥(brylinskiKostantFiltration e i ⊓
        ker (e + gradingOp 𝒜 - (m : K) • (1 : Module.End K V))) := by
  rw [degreeFiltration_inf_eigenspace_eq_brylinskiKostant 𝒜 hN hdeg m i]

/-- Equality of Poincaré polynomials of the shifted degree filtration and the Brylinski–Kostant
filtration on `ker (e + gradingOp 𝒜 - m • 1)`. -/
theorem filtrationPoincarePoly_degreeFiltration_eq_brylinskiKostantPoly
    (𝒜 : ℤ → Submodule K V) [DirectSum.Decomposition 𝒜]
    {e : Module.End K V} {N : ℕ} (hN : e ^ N = 0)
    (hdeg : ∀ m : ℤ, ∀ x ∈ 𝒜 m, e x ∈ 𝒜 (m + 2)) (m : ℤ) (M : ℕ) :
    filtrationPoincarePoly
        (fun i : ℕ ↦ (degreeFiltration 𝒜 (2 * (i : ℤ) + m)).comap
          (ker (e + gradingOp 𝒜 - (m : K) • (1 : Module.End K V))).subtype) M =
      brylinskiKostantPoly e (ker (e + gradingOp 𝒜 - (m : K) • (1 : Module.End K V))) M := by
  rw [brylinskiKostantPoly_def]; congr 1; funext i; ext ⟨v, hv⟩
  have hmem := SetLike.ext_iff.mp
    (degreeFiltration_inf_eigenspace_eq_brylinskiKostant 𝒜 hN hdeg m i) v
  simpa only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_inf, hv, and_true]
    using hmem

end ExpNilpotent

end GradedNilpotentComparison

/-! ### 4. Reciprocal and squared-variable Kostka–Foulkes polynomials -/

section ReciprocalKostkaFoulkes

section ReciprocalPoly

variable {R : Type u} [Semiring R]

/-- The **degree-`d` reciprocal polynomial** `∑_{i ≤ d} (p.coeff i) X^(d - i)` of `p : R[X]`. -/
noncomputable def reciprocalPoly (d : ℕ) (p : Polynomial R) : Polynomial R :=
  ∑ i ∈ range (d + 1), C (p.coeff i) * X ^ (d - i)

/-- Explicit unfolding of `reciprocalPoly`. -/
theorem reciprocalPoly_def (d : ℕ) (p : Polynomial R) :
    reciprocalPoly d p = ∑ i ∈ range (d + 1), C (p.coeff i) * X ^ (d - i) := (rfl)

@[simp, grind =]
theorem reciprocalPoly_coeff (d : ℕ) (p : Polynomial R) (k : ℕ) :
    (reciprocalPoly d p).coeff k = if k ≤ d then p.coeff (d - k) else 0 := by
  rw [reciprocalPoly_def]; change (Polynomial.lcoeff R k) (∑ i ∈ range (d + 1), _) = _
  rw [map_sum]; simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k ≤ d
  · rw [ite_eq_left hk, sum_eq_single (d - k)]
    · rw [ite_eq_left (Nat.sub_sub_self hk).symm]
    · intro i hi hne; have := Nat.le_of_lt_succ (mem_range.mp hi); exact ite_eq_right (by omega)
    · intro h; exact absurd (mem_range.mpr (by omega)) h
  · rw [ite_eq_right hk]
    refine sum_eq_zero fun i hi ↦ ite_eq_right ?_
    have := Nat.le_of_lt_succ (mem_range.mp hi); omega

@[simp]
theorem reciprocalPoly_zero (d : ℕ) : reciprocalPoly d (0 : Polynomial R) = 0 := by
  ext k; simp

@[simp]
theorem reciprocalPoly_one (d : ℕ) : reciprocalPoly d (1 : Polynomial R) = X ^ d := by
  ext k; rw [reciprocalPoly_coeff, Polynomial.coeff_X_pow]
  by_cases hkd : k ≤ d
  · rw [ite_eq_left hkd, Polynomial.coeff_one]; by_cases h : k = d
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  · rw [ite_eq_right hkd, ite_eq_right (by omega)]

@[simp]
theorem reciprocalPoly_add (d : ℕ) (p q : Polynomial R) :
    reciprocalPoly d (p + q) = reciprocalPoly d p + reciprocalPoly d q := by
  ext k; by_cases hk : k ≤ d <;> simp [hk]

/-- When `p.natDegree ≤ d`, `reciprocalPoly d p` agrees with Mathlib's `Polynomial.reflect d p`. -/
theorem reciprocalPoly_eq_reflect (d : ℕ) {p : Polynomial R} (hp : p.natDegree ≤ d) :
    reciprocalPoly d p = p.reflect d := by
  ext k; rw [reciprocalPoly_coeff, Polynomial.coeff_reflect]
  by_cases hk : k ≤ d
  · rw [ite_eq_left hk, Polynomial.revAt_le hk]
  · rw [ite_eq_right hk, Polynomial.revAt_eq_self_of_lt (not_le.mp hk)]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (not_le.mp hk))).symm

private lemma eval_finset_sum_semiring {ι : Type*} (s : Finset ι) (f : ι → Polynomial R) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, Polynomial.eval_add, ih]

/-- Evaluation of `reciprocalPoly d p` at `1` equals `p.eval 1` whenever `p.natDegree ≤ d`. -/
@[simp]
theorem reciprocalPoly_eval_one (d : ℕ) {p : Polynomial R} (hp : p.natDegree ≤ d) :
    (reciprocalPoly d p).eval 1 = p.eval 1 := by
  rw [reciprocalPoly_def, eval_finset_sum_semiring]
  simp only [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval_monomial, one_pow, mul_one]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp)]; simp

/-- Coefficient formula for `p.comp (X ^ 2)`: even degrees recover `p.coeff (k / 2)` and odd
degrees vanish. -/
theorem coeff_comp_X_sq (p : Polynomial R) (k : ℕ) :
    (p.comp (X ^ 2)).coeff k = if Even k then p.coeff (k / 2) else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, hp, hq, Polynomial.coeff_add]; split_ifs <;> simp
  | monomial n a =>
    rw [Polynomial.monomial_comp, ← pow_mul, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_monomial_apply]
    by_cases hk : Even k
    · rw [ite_eq_left hk]; rcases hk with ⟨m, rfl⟩; rw [show (m + m) / 2 = m by omega]
      by_cases hnm : n = m
      · subst hnm; rw [ite_eq_left (by omega), ite_eq_left rfl]
      · rw [ite_eq_right (by omega), ite_eq_right hnm]
    · rw [ite_eq_right hk, ite_eq_right fun h ↦ hk ⟨n, by omega⟩]

/-- Odd-degree coefficients of `p.comp (X ^ 2)` vanish. -/
theorem coeff_comp_X_sq_of_odd (p : Polynomial R) {k : ℕ} (hk : Odd k) :
    (p.comp (X ^ 2)).coeff k = 0 := by
  rw [coeff_comp_X_sq, ite_eq_right (Nat.not_even_iff_odd.mpr hk)]

/-- The `2 * k`-th coefficient of `p.comp (X ^ 2)` equals `p.coeff k`. -/
theorem coeff_comp_X_sq_two_mul (p : Polynomial R) (k : ℕ) :
    (p.comp (X ^ 2)).coeff (2 * k) = p.coeff k := by
  rw [coeff_comp_X_sq, ite_eq_left ⟨k, by ring⟩, Nat.mul_div_cancel_left k (by norm_num)]

/-- Squaring the variable commutes with `reciprocalPoly` upon doubling the shift degree. -/
@[simp]
theorem reciprocalPoly_comp_sq (d : ℕ) (p : Polynomial R) :
    (reciprocalPoly d p).comp (X ^ 2) = reciprocalPoly (2 * d) (p.comp (X ^ 2)) := by
  ext k; rw [coeff_comp_X_sq, reciprocalPoly_coeff, reciprocalPoly_coeff]
  by_cases hk : Even k
  · rcases hk with ⟨m, rfl⟩; rw [ite_eq_left ⟨m, rfl⟩, show (m + m) / 2 = m by omega]
    by_cases hmd : m ≤ d
    · rw [ite_eq_left hmd, ite_eq_left (by omega), show 2 * d - (m + m) = 2 * (d - m) by omega,
        coeff_comp_X_sq_two_mul]
    · rw [ite_eq_right hmd, ite_eq_right (by omega)]
  · rw [ite_eq_right hk]; split_ifs with hkd
    · rcases Nat.not_even_iff_odd.mp hk with ⟨m, rfl⟩
      exact (coeff_comp_X_sq_of_odd p ⟨d - m - 1, by omega⟩).symm
    · rfl

end ReciprocalPoly

section LusztigKostka

/-- The **reciprocal (Lusztig-shifted) Kostka–Foulkes polynomial**
`q ^ shift * K_{λ, μ}(q⁻¹)` built directly on `TauCeti.kostkaFoulkes`. -/
noncomputable def lusztigKostkaPoly {d : ℕ} (lam μ : d.Partition) (shift : ℕ) : Polynomial ℤ :=
  reciprocalPoly shift (TauCeti.kostkaFoulkes lam μ)

/-- Explicit unfolding of `lusztigKostkaPoly`. -/
theorem lusztigKostkaPoly_def {d : ℕ} (lam μ : d.Partition) (shift : ℕ) :
    lusztigKostkaPoly lam μ shift = reciprocalPoly shift (TauCeti.kostkaFoulkes lam μ) := (rfl)

@[simp]
theorem lusztigKostkaPoly_self {d : ℕ} (lam : d.Partition) (shift : ℕ) :
    lusztigKostkaPoly lam lam shift = X ^ shift := by
  rw [lusztigKostkaPoly_def, TauCeti.kostkaFoulkes_self, reciprocalPoly_one]

/-- Dominance vanishing: `lusztigKostkaPoly lam μ shift = 0` unless `lam.Dominates μ`. -/
theorem lusztigKostkaPoly_eq_zero_of_not_dominates {d : ℕ} {lam μ : d.Partition}
    (hnd : ¬ lam.Dominates μ) (shift : ℕ) : lusztigKostkaPoly lam μ shift = 0 := by
  rw [lusztigKostkaPoly_def, TauCeti.kostkaFoulkes_eq_zero_of_not_dominates hnd,
    reciprocalPoly_zero]

/-- Specialization at `1`: whenever `(TauCeti.kostkaFoulkes lam μ).natDegree ≤ shift`,
`lusztigKostkaPoly lam μ shift` evaluates at `1` to `TauCeti.kostkaNumber lam μ`. -/
@[simp]
theorem lusztigKostkaPoly_eval_one {d : ℕ} {lam μ : d.Partition} {shift : ℕ}
    (hdeg : (TauCeti.kostkaFoulkes lam μ).natDegree ≤ shift) :
    (lusztigKostkaPoly lam μ shift).eval 1 = (TauCeti.kostkaNumber lam μ : ℤ) := by
  rw [lusztigKostkaPoly_def, reciprocalPoly_eval_one shift hdeg, TauCeti.eval_one_kostkaFoulkes]

/-- Every odd-degree coefficient of `(lusztigKostkaPoly lam μ shift).comp (X ^ 2)` vanishes. -/
theorem coeff_lusztigKostkaPoly_comp_sq_of_odd {d : ℕ} (lam μ : d.Partition) (shift : ℕ)
    {k : ℕ} (hk : Odd k) : ((lusztigKostkaPoly lam μ shift).comp (X ^ 2)).coeff k = 0 :=
  coeff_comp_X_sq_of_odd (lusztigKostkaPoly lam μ shift) hk

/-- Specialization at `1` of the squared-variable Lusztig–Kostka–Foulkes polynomial. -/
theorem eval_one_lusztigKostkaPoly_comp_sq {d : ℕ} {lam μ : d.Partition} {shift : ℕ}
    (hdeg : (TauCeti.kostkaFoulkes lam μ).natDegree ≤ shift) :
    ((lusztigKostkaPoly lam μ shift).comp (X ^ 2)).eval 1 = (TauCeti.kostkaNumber lam μ : ℤ) := by
  rw [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
    lusztigKostkaPoly_eval_one hdeg]

end LusztigKostka

end ReciprocalKostkaFoulkes

/-! ### 5. Nontrivial `sl₂` witness and degree-`+1` sharpness counterexample -/

section Witnesses

private def axis0 : Submodule ℚ (ℚ × ℚ × ℚ) := ker (LinearMap.snd ℚ ℚ (ℚ × ℚ))

private def axis1 : Submodule ℚ (ℚ × ℚ × ℚ) :=
  ker (LinearMap.fst ℚ ℚ (ℚ × ℚ)) ⊓ ker (LinearMap.snd ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ (ℚ × ℚ))

private def axis2 : Submodule ℚ (ℚ × ℚ × ℚ) :=
  ker (LinearMap.fst ℚ ℚ (ℚ × ℚ)) ⊓ ker (LinearMap.fst ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ (ℚ × ℚ))

/-- Coordinate `ℤ`-grading of `ℚ × ℚ × ℚ` placing the three axes in degrees `d0, d1, d2`. -/
def tripleGrading (d0 d1 d2 : ℤ) (m : ℤ) : Submodule ℚ (ℚ × ℚ × ℚ) :=
  if m = d0 then axis0 else if m = d1 then axis1 else if m = d2 then axis2 else ⊥

/-- Explicit unfolding of `tripleGrading`. -/
theorem tripleGrading_def (d0 d1 d2 : ℤ) (m : ℤ) :
    tripleGrading d0 d1 d2 m =
      if m = d0 then ker (LinearMap.snd ℚ ℚ (ℚ × ℚ))
      else if m = d1 then
        ker (LinearMap.fst ℚ ℚ (ℚ × ℚ)) ⊓ ker (LinearMap.snd ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ (ℚ × ℚ))
      else if m = d2 then
        ker (LinearMap.fst ℚ ℚ (ℚ × ℚ)) ⊓ ker (LinearMap.fst ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ (ℚ × ℚ))
      else ⊥ := (rfl)

/-- `tripleGrading d0 d1 d2` is an internal direct sum whenever `d0, d1, d2` are distinct. -/
theorem tripleGrading_isInternal (d0 d1 d2 : ℤ) (h01 : d0 ≠ d1) (h02 : d0 ≠ d2)
    (h12 : d1 ≠ d2) : DirectSum.IsInternal (tripleGrading d0 d1 d2) := by
  constructor
  · rw [injective_iff_map_eq_zero]; intro u hu
    have hsum : ∑ i ∈ u.support, (u i : ℚ × ℚ × ℚ) = 0 := by
      simpa only [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum] using hu
    have hcoords (i : ℤ) : (i ≠ d0 → (u i : ℚ × ℚ × ℚ).1 = 0) ∧
        (i ≠ d1 → (u i : ℚ × ℚ × ℚ).2.1 = 0) ∧ (i ≠ d2 → (u i : ℚ × ℚ × ℚ).2.2 = 0) := by
      have hm := (u i).2
      by_cases h0 : i = d0
      · subst h0; have h : (u i : ℚ × ℚ × ℚ) ∈ axis0 := by simpa [tripleGrading] using hm
        exact ⟨(absurd rfl ·), fun _ ↦ (Prod.ext_iff.mp h).1, fun _ ↦ (Prod.ext_iff.mp h).2⟩
      · by_cases h1 : i = d1
        · subst h1; have h : (u i : ℚ × ℚ × ℚ) ∈ axis1 := by simpa [tripleGrading, h0] using hm
          exact ⟨fun _ ↦ h.1, (absurd rfl ·), fun _ ↦ h.2⟩
        · by_cases h2 : i = d2
          · subst h2; have h : (u i : ℚ × ℚ × ℚ) ∈ axis2 := by
              simpa [tripleGrading, h0, h1] using hm
            exact ⟨fun _ ↦ h.1, fun _ ↦ h.2, (absurd rfl ·)⟩
          · simp [show (u i : ℚ × ℚ × ℚ) = 0 by simpa [tripleGrading, h0, h1, h2] using hm]
    have hpick (d : ℤ) (f : ℚ × ℚ × ℚ →+ ℚ) (hf : ∀ i, i ≠ d → f (u i) = 0) : f (u d) = 0 := by
      have hc := congrArg f hsum; rw [map_sum, map_zero] at hc
      by_cases hd : d ∈ u.support
      · rwa [sum_eq_single d (fun i _ hi ↦ hf i hi) (fun h ↦ absurd hd h)] at hc
      · simp [show u d = 0 by by_contra h; exact hd ((DFinsupp.mem_support_toFun _ _).mpr h)]
    have h0 := hpick d0 (AddMonoidHom.fst ℚ (ℚ × ℚ)) fun i hi ↦ (hcoords i).1 hi
    have h1 := hpick d1 ((AddMonoidHom.fst ℚ ℚ).comp (AddMonoidHom.snd ℚ (ℚ × ℚ)))
      fun i hi ↦ (hcoords i).2.1 hi
    have h2 := hpick d2 ((AddMonoidHom.snd ℚ ℚ).comp (AddMonoidHom.snd ℚ (ℚ × ℚ)))
      fun i hi ↦ (hcoords i).2.2 hi
    ext i : 1; refine Subtype.ext ?_; ext
    · exact if hi : i = d0 then hi ▸ h0 else (hcoords i).1 hi
    · exact if hi : i = d1 then hi ▸ h1 else (hcoords i).2.1 hi
    · exact if hi : i = d2 then hi ▸ h2 else (hcoords i).2.2 hi
  · intro ⟨x, y, z⟩
    refine ⟨DirectSum.of _ d0 ⟨(x, 0, 0), by simp [tripleGrading, axis0]⟩ +
      DirectSum.of _ d1 ⟨(0, y, 0), by simp [tripleGrading, h01.symm, axis1]⟩ +
      DirectSum.of _ d2 ⟨(0, 0, z), by simp [tripleGrading, h02.symm, h12.symm, axis2]⟩, ?_⟩
    simp only [map_add, DirectSum.coeAddMonoidHom_of]; ext <;> simp

private lemma gradingOp_tripleGrading_apply (d0 d1 d2 : ℤ)
    [DirectSum.Decomposition (tripleGrading d0 d1 d2)] (h01 : d0 ≠ d1) (h02 : d0 ≠ d2)
    (h12 : d1 ≠ d2) (v : ℚ × ℚ × ℚ) :
    gradingOp (tripleGrading d0 d1 d2) v =
      ((d0 : ℚ) * v.1, (d1 : ℚ) * v.2.1, (d2 : ℚ) * v.2.2) := by
  conv_lhs => rw [show v = (v.1, 0, 0) + (0, v.2.1, 0) + (0, 0, v.2.2) by ext <;> simp]
  rw [map_add, map_add,
    gradingOp_apply_of_mem _ (by simp [tripleGrading, axis0] :
      (v.1, (0 : ℚ), (0 : ℚ)) ∈ tripleGrading d0 d1 d2 d0),
    gradingOp_apply_of_mem _ (by simp [tripleGrading, h01.symm, axis1] :
      ((0 : ℚ), v.2.1, (0 : ℚ)) ∈ tripleGrading d0 d1 d2 d1),
    gradingOp_apply_of_mem _ (by simp [tripleGrading, h02.symm, h12.symm, axis2] :
      ((0 : ℚ), (0 : ℚ), v.2.2) ∈ tripleGrading d0 d1 d2 d2)]
  ext <;> simp

/-- The nilpotent raising operator `e (x, y, z) = (0, x, y)` on `ℚ × ℚ × ℚ`. -/
def sl2Raising : Module.End ℚ (ℚ × ℚ × ℚ) where
  toFun v := (0, v.1, v.2.1)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

@[simp]
theorem sl2Raising_apply (v : ℚ × ℚ × ℚ) : sl2Raising v = (0, v.1, v.2.1) := (rfl)

/-- The raising operator `sl2Raising` is nilpotent of index `3`. -/
theorem sl2Raising_pow_three : sl2Raising ^ 3 = 0 :=
  LinearMap.ext fun ⟨_, _, _⟩ ↦ by simp [pow_succ, mul_apply_eq_comp]

private lemma sl2Raising_mem_tripleGrading {d0 d1 d2 s : ℤ} (h1 : d1 = d0 + s) (h2 : d2 = d1 + s)
    (h01 : d0 ≠ d1) (h02 : d0 ≠ d2) (h12 : d1 ≠ d2) (m : ℤ) (v : ℚ × ℚ × ℚ)
    (hv : v ∈ tripleGrading d0 d1 d2 m) : sl2Raising v ∈ tripleGrading d0 d1 d2 (m + s) := by
  by_cases hm0 : m = d0
  · subst hm0; have ha : v ∈ axis0 := by simpa [tripleGrading] using hv
    have h21 : v.2.1 = 0 := (Prod.ext_iff.mp ha).1
    rw [← h1]; simp [tripleGrading, h01.symm, axis1, h21]
  · by_cases hm1 : m = d1
    · subst hm1; have ha : v ∈ axis1 := by simpa [tripleGrading, hm0] using hv
      have h10 : v.1 = 0 := ha.1
      rw [← h2]; simp [tripleGrading, h02.symm, h12.symm, axis2, h10]
    · by_cases hm2 : m = d2
      · subst hm2; have ha : v ∈ axis2 := by simpa [tripleGrading, hm0, hm1] using hv
        have h12' : v.1 = 0 ∧ v.2.1 = 0 := ⟨ha.1, ha.2⟩
        rw [show sl2Raising v = 0 by ext <;> simp [h12'.1, h12'.2]]; exact Submodule.zero_mem _
      · rw [show v = 0 by simpa [tripleGrading, hm0, hm1, hm2] using hv, map_zero]
        exact Submodule.zero_mem _

/-- The 3-dimensional `ℤ`-grading of `ℚ × ℚ × ℚ` in degrees `-2, 0, 2` (adjoint `sl₂(ℚ)`). -/
@[expose] def sl2Grading : ℤ → Submodule ℚ (ℚ × ℚ × ℚ) := tripleGrading (-2) 0 2

/-- Direct-sum decomposition instance for `sl2Grading`. -/
noncomputable instance instDecompositionSl2Grading : DirectSum.Decomposition sl2Grading :=
  (tripleGrading_isInternal (-2) 0 2 (by decide) (by decide) (by decide)).chooseDecomposition

/-- `sl2Raising` is homogeneous of degree `+2` for `sl2Grading`. -/
theorem sl2Raising_mem_grading (m : ℤ) (v : ℚ × ℚ × ℚ) (hv : v ∈ sl2Grading m) :
    sl2Raising v ∈ sl2Grading (m + 2) :=
  sl2Raising_mem_tripleGrading (s := 2) rfl rfl (by decide) (by decide) (by decide) m v hv

@[simp]
theorem gradingOp_sl2Grading_apply (v : ℚ × ℚ × ℚ) :
    gradingOp sl2Grading v = (-2 * v.1, 0, 2 * v.2.2) := by
  simpa [sl2Grading] using @gradingOp_tripleGrading_apply (-2) 0 2 instDecompositionSl2Grading
    (by decide) (by decide) (by decide) v

/-- Nontrivial verification of `degreeFiltration_inf_eigenspace_eq_brylinskiKostant` on `ℚ³`. -/
theorem sl2_degreeFiltration_inf_eigenspace_eq_brylinskiKostant (m i : ℤ) :
    degreeFiltration sl2Grading (2 * i + m) ⊓
        ker (sl2Raising + gradingOp sl2Grading - (m : ℚ) • (1 : Module.End ℚ _)) =
      brylinskiKostantFiltration sl2Raising i ⊓
        ker (sl2Raising + gradingOp sl2Grading - (m : ℚ) • (1 : Module.End ℚ _)) :=
  degreeFiltration_inf_eigenspace_eq_brylinskiKostant sl2Grading sl2Raising_pow_three
    sl2Raising_mem_grading m i

/-- Non-vacuity witness: `(8, -4, 1)` lies in the `(-2)`-eigenspace of `e + h` and strictly
separates filtration levels `i = 1` and `i = 2`. -/
theorem sl2_exists_mem_eigenspace_separating_filtration :
    ∃ v : ℚ × ℚ × ℚ, v ≠ 0 ∧
      v ∈ ker (sl2Raising + gradingOp sl2Grading - ((-2 : ℤ) : ℚ) • (1 : Module.End ℚ _)) ∧
      v ∈ degreeFiltration sl2Grading (2 * 2 + (-2)) ∧
      v ∈ brylinskiKostantFiltration sl2Raising 2 ∧
      v ∉ degreeFiltration sl2Grading (2 * 1 + (-2)) ∧
      v ∉ brylinskiKostantFiltration sl2Raising 1 := by
  let v : ℚ × ℚ × ℚ := (8, -4, 1)
  have hker : v ∈ ker (sl2Raising + gradingOp sl2Grading -
      ((-2 : ℤ) : ℚ) • (1 : Module.End ℚ _)) := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      one_apply_eq_self, sl2Raising_apply, gradingOp_sl2Grading_apply]
    ext <;> norm_num [v]
  have hbk2 : v ∈ brylinskiKostantFiltration sl2Raising 2 := by
    rw [brylinskiKostantFiltration_eq_top_of_pow_eq_zero sl2Raising_pow_three (by omega)]; trivial
  have hdeg2 : v ∈ degreeFiltration sl2Grading (2 * 2 + (-2)) :=
    (Submodule.mem_inf.mp ((SetLike.ext_iff.mp
      (sl2_degreeFiltration_inf_eigenspace_eq_brylinskiKostant (-2) 2) v).mpr
      (Submodule.mem_inf.mpr ⟨hbk2, hker⟩))).1
  have hnbk1 : v ∉ brylinskiKostantFiltration sl2Raising 1 := by
    rw [mem_brylinskiKostantFiltration_of_nonneg (by omega)]; intro h0
    simpa [v, pow_succ, mul_apply_eq_comp] using congrArg (fun p : ℚ × ℚ × ℚ ↦ p.2.2) h0
  have hndeg1 : v ∉ degreeFiltration sl2Grading (2 * 1 + (-2)) := fun hdeg1 ↦
    hnbk1 (Submodule.mem_inf.mp ((SetLike.ext_iff.mp
      (sl2_degreeFiltration_inf_eigenspace_eq_brylinskiKostant (-2) 1) v).mp
      (Submodule.mem_inf.mpr ⟨hdeg1, hker⟩))).1
  exact ⟨v, by norm_num [v], hker, hdeg2, hbk2, hndeg1, hnbk1⟩

/-- Consecutive `ℤ`-grading of `ℚ × ℚ × ℚ` in degrees `0, 1, 2`. -/
@[expose] def deg1Grading : ℤ → Submodule ℚ (ℚ × ℚ × ℚ) := tripleGrading 0 1 2

/-- Direct-sum decomposition instance for `deg1Grading`. -/
noncomputable instance instDecompositionDeg1Grading : DirectSum.Decomposition deg1Grading :=
  (tripleGrading_isInternal 0 1 2 (by decide) (by decide) (by decide)).chooseDecomposition

/-- Nilpotent degree-`+1` raising operator `(x, y, z) ↦ (0, x, y)` on `ℚ × ℚ × ℚ`. -/
def deg1Raising : Module.End ℚ (ℚ × ℚ × ℚ) := sl2Raising

/-- Explicit unfolding of `deg1Raising`. -/
theorem deg1Raising_def : deg1Raising = sl2Raising := (rfl)

/-- The operator `deg1Raising` is nilpotent of index `3`. -/
theorem deg1Raising_pow_three : deg1Raising ^ 3 = 0 := sl2Raising_pow_three

/-- `deg1Raising` is homogeneous of degree `+1` for `deg1Grading`. -/
theorem deg1Raising_mem_grading (m : ℤ) (v : ℚ × ℚ × ℚ) (hv : v ∈ deg1Grading m) :
    deg1Raising v ∈ deg1Grading (m + 1) :=
  sl2Raising_mem_tripleGrading (s := 1) rfl rfl (by decide) (by decide) (by decide) m v hv

@[simp]
theorem gradingOp_deg1Grading_apply (v : ℚ × ℚ × ℚ) :
    gradingOp deg1Grading v = (0, v.2.1, 2 * v.2.2) := by
  simpa [deg1Grading] using @gradingOp_tripleGrading_apply 0 1 2 instDecompositionDeg1Grading
    (by decide) (by decide) (by decide) v

/-- **Sharpness counterexample (conjugation)**: for nilpotent `e` of degree `+1`,
`exp(e / 2) * (e + h) ≠ h * exp(e / 2)`. -/
theorem deg1_expHalf_comp_add_gradingOp_ne :
    expNilpotent (1 / 2 : ℚ) deg1Raising 3 * (deg1Raising + gradingOp deg1Grading) ≠
      gradingOp deg1Grading * expNilpotent (1 / 2 : ℚ) deg1Raising 3 := by
  intro heq
  have h1 := congrArg (fun f : Module.End ℚ (ℚ × ℚ × ℚ) ↦ (f (1, 0, 0)).2.1) heq
  simp only [expNilpotent_def, sum_range_succ, range_zero, sum_empty, zero_add, mul_apply_eq_comp,
    LinearMap.add_apply, LinearMap.smul_apply, pow_zero, pow_succ, one_apply_eq_self, deg1Raising,
    sl2Raising_apply, gradingOp_deg1Grading_apply] at h1
  norm_num at h1

/-- **Sharpness counterexample (filtration comparison)**: for nilpotent `e` of degree `+1`, the
shifted degree filtration and Brylinski–Kostant filtration disagree on `ker (e + h)`. -/
theorem deg1_degreeFiltration_inf_eigenspace_ne_brylinskiKostant :
    degreeFiltration deg1Grading (2 * 1 + 0) ⊓
        ker (deg1Raising + gradingOp deg1Grading - (0 : ℚ) • (1 : Module.End ℚ _)) ≠
      brylinskiKostantFiltration deg1Raising 1 ⊓
        ker (deg1Raising + gradingOp deg1Grading - (0 : ℚ) • (1 : Module.End ℚ _)) := by
  intro heq; let w : ℚ × ℚ × ℚ := (2, -2, 1)
  have hker : w ∈ ker (deg1Raising + gradingOp deg1Grading - (0 : ℚ) • (1 : Module.End ℚ _)) := by
    rw [LinearMap.mem_ker]; ext <;> simp [w, deg1Raising]
  have hdeg : w ∈ degreeFiltration deg1Grading (2 * 1 + 0) := by
    rw [show w = (2, 0, 0) + (0, -2, 0) + (0, 0, 1) by ext <;> simp [w]]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (le_degreeFiltration deg1Grading (j := 0) (by omega)
        (by simp [deg1Grading, tripleGrading, axis0]))
      (le_degreeFiltration deg1Grading (j := 1) (by omega)
        (by simp [deg1Grading, tripleGrading, axis1])))
      (le_degreeFiltration deg1Grading (j := 2) (by omega)
        (by simp [deg1Grading, tripleGrading, axis2]))
  have hbk : w ∈ brylinskiKostantFiltration deg1Raising 1 :=
    (Submodule.mem_inf.mp ((SetLike.ext_iff.mp heq w).mp
      (Submodule.mem_inf.mpr ⟨hdeg, hker⟩))).1
  rw [mem_brylinskiKostantFiltration_of_nonneg (by omega)] at hbk
  simpa [w, deg1Raising, pow_succ, mul_apply_eq_comp] using
    congrArg (fun p : ℚ × ℚ × ℚ ↦ p.2.2) hbk

end Witnesses

end PaperLib.LieAlgebra
