/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-!
# Perfect Amplitude-One-Two Iwasawa Complexes, Galois Involutions, and Cramer Reflexivity
This module develops the homological and commutative-algebraic theory of perfect cochain complexes
concentrated in degrees one and two for Euler systems and Iwasawa cohomology, following K. Kato
(2004), *p-adic Hodge theory and values of zeta functions of modular forms*, Astérisque **295**,
Proposition 12.4 and Section 16.4, J. Nekovář (2006), *Selmer Complexes*, Astérisque **310**,
Proposition 4.2.3, and J. Neukirch, A. Schmidt, and K. Wingberg (2008), *Cohomology of Number
Fields*, 2nd ed., Grundlehren der mathematischen Wissenschaften **323**, Chapter V, Section 3.
-/
@[expose] public section
namespace PaperLib.NumberTheory.EulerSystems.KatoPerfectIwasw
universe u v
/-! ### 1. Perfect Amplitude-One-Two Complexes, Dual Differentials, and Strict Torsion-Freeness -/
section AmplitudeOneTwo
/-- Finite-free cochain presentation `P₁ →[d] P₂` concentrated in degrees `1` and `2`. -/
structure PerfectIwasawaComplex (Λ : Type u) [CommRing Λ] (r₁ r₂ : ℕ) where
  /-- The degree-one cochain differential `(Fin r₁ → Λ) →ₗ[Λ] (Fin r₂ → Λ)`. -/
  diff : (Fin r₁ → Λ) →ₗ[Λ] (Fin r₂ → Λ)

/-- Construct a `PerfectIwasawaComplex` from its `r₂ × r₁` matrix in the standard basis. -/
def ofMatrix {Λ : Type u} [CommRing Λ] {r₁ r₂ : ℕ} (M : Matrix (Fin r₂) (Fin r₁) Λ) :
    PerfectIwasawaComplex Λ r₁ r₂ := ⟨Matrix.toLin' M⟩

/-- Standard-basis `r₂ × r₁` presentation matrix attached to `C : PerfectIwasawaComplex Λ r₁ r₂`. -/
def diffMatrix {Λ : Type u} [CommRing Λ] {r₁ r₂ : ℕ} (C : PerfectIwasawaComplex Λ r₁ r₂) : Matrix
    (Fin r₂) (Fin r₁) Λ := LinearMap.toMatrix' C.diff

/-- Recovering the matrix of `ofMatrix M` yields `M`. -/
@[scoped simp] theorem diffMatrix_ofMatrix {Λ : Type u} [CommRing Λ] {r₁ r₂ : ℕ} (M : Matrix (Fin
    r₂) (Fin r₁) Λ) : diffMatrix (ofMatrix M) = M := LinearMap.toMatrix'_toLin' M

/-- Reconstructing a complex via `ofMatrix (diffMatrix C)` recovers `C`. -/
@[scoped simp] theorem ofMatrix_diffMatrix {Λ : Type u} [CommRing Λ] {r₁ r₂ : ℕ} (C :
    PerfectIwasawaComplex Λ r₁ r₂) : ofMatrix (diffMatrix C) = C := by
  cases C with
  | mk d => simp only [ofMatrix, diffMatrix, Matrix.toLin'_toMatrix']

/-- Evaluating `C.diff x` equals `Matrix.mulVec (diffMatrix C) x`. -/
theorem diff_apply_eq_mulVec {Λ : Type u} [CommRing Λ] {r₁ r₂ : ℕ} (C : PerfectIwasawaComplex Λ r₁
    r₂) (x : Fin r₁ → Λ) : C.diff x = (diffMatrix C).mulVec x :=
  LinearMap.congr_fun (Matrix.toLin'_toMatrix' C.diff).symm x

/-- First cohomology submodule `H¹(C•) = ker(d) ≤ (Fin r₁ → Λ)`. -/
def firstCohomology {Λ : Type u} [CommRing Λ] {r₁ r₂ : ℕ} (C : PerfectIwasawaComplex Λ r₁ r₂) :
    Submodule Λ (Fin r₁ → Λ) := LinearMap.ker C.diff

/-- Coboundary image submodule `im(d) ≤ (Fin r₂ → Λ)` presenting `H²(C•) = coker(d)`. -/
def secondCohomologyRel {Λ : Type u} [CommRing Λ] {r₁ r₂ : ℕ} (C : PerfectIwasawaComplex Λ r₁ r₂) :
    Submodule Λ (Fin r₂ → Λ) := LinearMap.range C.diff

/-- Canonical quotient map `(Fin r₂ → Λ) →ₗ[Λ] ((Fin r₂ → Λ) ⧸ secondCohomologyRel C)`. -/
def secondCohomologyMk {Λ : Type u} [CommRing Λ] {r₁ r₂ : ℕ} (C : PerfectIwasawaComplex Λ r₁ r₂) :
    (Fin r₂ → Λ) →ₗ[Λ] ((Fin r₂ → Λ) ⧸ secondCohomologyRel C) := (secondCohomologyRel C).mkQ

/-- Kernel of `secondCohomologyMk C` equals `secondCohomologyRel C`. -/
@[scoped simp] theorem ker_secondCohomologyMk {Λ : Type u} [CommRing Λ] {r₁ r₂ : ℕ} (C :
    PerfectIwasawaComplex Λ r₁ r₂) : LinearMap.ker (secondCohomologyMk C) = secondCohomologyRel C :=
  Submodule.ker_mkQ (secondCohomologyRel C)

/-- Canonical projection `secondCohomologyMk C` onto `H²(C•)` is surjective. -/
theorem surjective_secondCohomologyMk {Λ : Type u} [CommRing Λ] {r₁ r₂ : ℕ} (C :
    PerfectIwasawaComplex Λ r₁ r₂) : Function.Surjective (secondCohomologyMk C) :=
  Submodule.mkQ_surjective (secondCohomologyRel C)

/-- Dual-transpose differential `dᵗ : (Fin r₂ → Λ) →ₗ[Λ] (Fin r₁ → Λ)` on dual coordinates. -/
def dualDiffMap {Λ : Type u} [CommRing Λ] {r₁ r₂ : ℕ} (C : PerfectIwasawaComplex Λ r₁ r₂) : (Fin r₂
    → Λ) →ₗ[Λ] (Fin r₁ → Λ) := Matrix.toLin' (Matrix.transpose (diffMatrix C))

/-- Dual perfect complex `(C•)* = [P₂* →[dᵗ] P₁*]` attached to `C`. -/
def dualComplex {Λ : Type u} [CommRing Λ] {r₁ r₂ : ℕ} (C : PerfectIwasawaComplex Λ r₁ r₂) :
    PerfectIwasawaComplex Λ r₂ r₁ := ⟨dualDiffMap C⟩

/-- Bidual involution law `dualDiffMap (dualComplex C) = C.diff`. -/
@[scoped simp] theorem dualDiffMap_dualComplex {Λ : Type u} [CommRing Λ] {r₁ r₂ : ℕ} (C :
    PerfectIwasawaComplex Λ r₁ r₂) : dualDiffMap (dualComplex C) = C.diff := by
  dsimp only [dualComplex, dualDiffMap, diffMatrix]
  rw [LinearMap.toMatrix'_toLin', Matrix.transpose_transpose, Matrix.toLin'_toMatrix']

/-- Standard dot-product adjunction `dotProduct (C.diff x) y = dotProduct x (dualDiffMap C y)`. -/
theorem dotProduct_diff_eq_dualDiffMap {Λ : Type u} [CommRing Λ] {r₁ r₂ : ℕ} (C :
    PerfectIwasawaComplex Λ r₁ r₂) (x : Fin r₁ → Λ) (y : Fin r₂ → Λ) : dotProduct (C.diff x) y =
    dotProduct x (dualDiffMap C y) := by
  rw [diff_apply_eq_mulVec, dualDiffMap, Matrix.toLin'_apply, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, dotProduct_comm]

/-- Pointwise non-scalarity of `dualDiffMap` on a square presentation with nonzero off-diagonal
`(i, j)`. -/
theorem exists_dualDiffMap_ne_smul {Λ : Type u} [CommRing Λ] {r : ℕ}
    (C : PerfectIwasawaComplex Λ r r) {i j : Fin r} (hij : i ≠ j)
    (h_entry : diffMatrix C i j ≠ 0) (c : Λ) :
    ∃ y : Fin r → Λ, dualDiffMap C y ≠ c • y := by
  refine ⟨Pi.single i (1 : Λ), fun h_eq ↦ h_entry ?_⟩
  have h_app := congrFun h_eq j
  rw [dualDiffMap, Matrix.toLin'_apply, Pi.smul_apply, Pi.single_eq_of_ne hij.symm,
    smul_zero] at h_app
  simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using h_app

/-- Nekovář transpose injectivity: if `H²(C•)` is `Λ`-torsion over a domain, `ker(dᵗ) = ⊥`. -/
theorem ker_dualDiffMap_eq_bot_of_isTorsion {Λ : Type u} [CommRing Λ] [IsDomain Λ] {r₁ r₂ : ℕ} (C :
    PerfectIwasawaComplex Λ r₁ r₂) (htors : Module.IsTorsion Λ ((Fin r₂ → Λ) ⧸ secondCohomologyRel
    C)) : LinearMap.ker (dualDiffMap C) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro y hy
  ext i
  obtain ⟨⟨s, hs_mem⟩, hs_kill⟩ := @htors (secondCohomologyMk C (Pi.single i 1))
  rw [Submonoid.smul_def, ← map_smul, ← LinearMap.mem_ker, ker_secondCohomologyMk] at hs_kill
  obtain ⟨x, hx⟩ := hs_kill
  have h_adj := dotProduct_diff_eq_dualDiffMap C x y
  rw [hx, LinearMap.mem_ker.mp hy, dotProduct_zero] at h_adj
  simp only [dotProduct, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h_adj
  exact (mul_eq_zero.mp h_adj).resolve_left (mem_nonZeroDivisors_iff_ne_zero.mp hs_mem)

/-- Strict `Λ`-torsion-freeness of `H¹(C•)` in amplitude `[1, 2]`: `a • z = 0 ↔ a = 0 ∨ z = 0`. -/
theorem firstCohomology_smul_eq_zero_iff {Λ : Type u} [CommRing Λ] [IsDomain Λ] {r₁ r₂ : ℕ} (C :
    PerfectIwasawaComplex Λ r₁ r₂) (a : Λ) (z : firstCohomology C) : a • z = 0 ↔ a = 0 ∨ z = 0 :=
    smul_eq_zero

/-- Every `Λ`-torsion submodule inside `firstCohomology C` over an integral domain is `⊥`. -/
theorem eq_bot_of_isTorsion_le_firstCohomology {Λ : Type u} [CommRing Λ] [IsDomain Λ] {r₁ r₂ : ℕ} (C
    : PerfectIwasawaComplex Λ r₁ r₂) (N : Submodule Λ (firstCohomology C)) (hN : Module.IsTorsion Λ
    N) : N = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro z hz
  obtain ⟨⟨a, ha_mem⟩, ha_kill⟩ := @hN ⟨z, hz⟩
  exact (smul_eq_zero.mp (congrArg Subtype.val ha_kill)).resolve_left
    (mem_nonZeroDivisors_iff_ne_zero.mp ha_mem)

/-- Over an integral domain `Λ`, any submodule of `firstCohomology C` killed by `a ≠ 0` is `⊥`. -/
theorem eq_bot_of_mem_annihilator_firstCohomology {Λ : Type u} [CommRing Λ] [IsDomain Λ] {r₁ r₂ : ℕ}
    (C : PerfectIwasawaComplex Λ r₁ r₂) (N : Submodule Λ (firstCohomology C)) {a : Λ} (ha : a ≠ 0)
    (h_ann : a ∈ Module.annihilator Λ N) : N = ⊥ := by
  rw [Submodule.eq_bot_iff]
  refine fun z hz ↦ (smul_eq_zero.mp ?_).resolve_left ha
  exact congrArg Subtype.val (Module.mem_annihilator.mp h_ann ⟨z, hz⟩)

/-- Over an infinite integral domain `Λ`, `firstCohomology C` has zero nonzero finite submodules. -/
theorem eq_bot_of_finite_le_firstCohomology {Λ : Type u} [CommRing Λ] [IsDomain Λ] [Infinite Λ] {r₁
    r₂ : ℕ} (C : PerfectIwasawaComplex Λ r₁ r₂) (N : Submodule Λ (firstCohomology C)) [Finite N] : N
    = ⊥ := by
  refine eq_bot_of_isTorsion_le_firstCohomology C N (fun x ↦ ?_)
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun r : Λ ↦ r • x)
  refine ⟨⟨a - b, mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.mpr hab)⟩, Subtype.ext (Subtype.ext
    (funext fun i ↦ ?_))⟩
  have hi := congrFun (congrArg Subtype.val (congrArg Subtype.val heq)) i
  simp only [SetLike.val_smul, Submonoid.smul_def, ZeroMemClass.coe_zero, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul] at hi ⊢
  linear_combination hi
end AmplitudeOneTwo
/-! ### 2. Euler-Poincaré Rank Identity and Zeroth Fitting Ideals -/
section EulerPoincareAndFitting
/-- Over an integral domain `Λ`, a `Λ`-module `M` is `Λ`-torsion iff `Module.rank Λ M = 0`. -/
theorem isTorsion_iff_rank_eq_zero {Λ : Type u} {M : Type v} [CommRing Λ] [IsDomain Λ] [AddCommGroup
    M] [Module Λ M] : Module.IsTorsion Λ M ↔ Module.rank Λ M = 0 := by
  rw [rank_eq_zero_iff]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨⟨a, ha⟩, hax⟩ := @h x
    exact ⟨a, mem_nonZeroDivisors_iff_ne_zero.mp ha, hax⟩
  · obtain ⟨a, ha, hax⟩ := h x
    exact ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩, hax⟩

/-- Integer-valued Euler-Poincaré characteristic formula `(n₁ : ℤ) - n₂ = r₁ - r₂` for `C`. -/
theorem exists_nat_ranks_eulerPoincare {Λ : Type u} [CommRing Λ] [IsDomain Λ] {r₁ r₂ : ℕ} (C :
    PerfectIwasawaComplex Λ r₁ r₂) : ∃ n₁ n₂ : ℕ, Module.rank Λ (firstCohomology C) = (n₁ :
    Cardinal.{u}) ∧ Module.rank Λ ((Fin r₂ → Λ) ⧸ secondCohomologyRel C) = (n₂ : Cardinal.{u}) ∧ (n₁
    : ℤ) - (n₂ : ℤ) = (r₁ : ℤ) - (r₂ : ℤ) := by
  have h_rn := LinearMap.lift_rank_range_add_rank_ker C.diff
  simp only [Cardinal.lift_id, rank_fin_fun] at h_rn
  have h_quot := rank_quotient_add_rank_of_isDomain (secondCohomologyRel C)
  rw [rank_fin_fun] at h_quot
  have h_im_lt : Module.rank Λ (secondCohomologyRel C) < Cardinal.aleph0 :=
    lt_of_le_of_lt (Submodule.rank_le _) (by simp)
  have h_h1_lt : Module.rank Λ (firstCohomology C) < Cardinal.aleph0 :=
    lt_of_le_of_lt (Submodule.rank_le _) (by simp)
  have h_h2_le : Module.rank Λ ((Fin r₂ → Λ) ⧸ secondCohomologyRel C) ≤ (r₂ : Cardinal.{u}) := by
    rw [← h_quot]
    exact le_self_add
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp h_im_lt
  obtain ⟨n₁, hn₁⟩ := Cardinal.lt_aleph0.mp h_h1_lt
  obtain ⟨n₂, hn₂⟩ := Cardinal.lt_aleph0.mp (lt_of_le_of_lt h_h2_le Cardinal.natCast_lt_aleph0)
  change Module.rank Λ (secondCohomologyRel C) + Module.rank Λ (firstCohomology C) = (r₁ :
    Cardinal.{u}) at h_rn
  rw [hm, hn₁] at h_rn
  rw [hm, hn₂] at h_quot
  have h_nat₁ : m + n₁ = r₁ := by exact_mod_cast h_rn
  have h_nat₂ : n₂ + m = r₂ := by exact_mod_cast h_quot
  exact ⟨n₁, n₂, hn₁, hn₂, by omega⟩

/-- Unconditional cardinal Euler-Poincaré rank identity `rk H¹ + r₂ = rk H² + r₁`. -/
theorem eulerPoincare_rank_add_eq {Λ : Type u} [CommRing Λ] [IsDomain Λ] {r₁ r₂ : ℕ} (C :
    PerfectIwasawaComplex Λ r₁ r₂) : Module.rank Λ (firstCohomology C) + (r₂ : Cardinal.{u}) =
    Module.rank Λ ((Fin r₂ → Λ) ⧸ secondCohomologyRel C) + (r₁ : Cardinal.{u}) := by
  obtain ⟨n₁, n₂, hn₁, hn₂, h_int⟩ := exists_nat_ranks_eulerPoincare C
  have h_nat : n₁ + r₂ = n₂ + r₁ := by omega
  rw [hn₁, hn₂]
  exact_mod_cast h_nat

/-- Zeroth Fitting ideal `Fitt₀(H²(C•))` generated by `r₂ × r₂` column minors of `diffMatrix C`. -/
def cokerFittingIdeal {Λ : Type u} [CommRing Λ] {r₁ r₂ : ℕ} (C : PerfectIwasawaComplex Λ r₁ r₂) :
    Ideal Λ :=
  Ideal.span (Set.range fun cols : Fin r₂ → Fin r₁ ↦ ((diffMatrix C).submatrix id cols).det)

/-- For a square `r × r` complex `C`, `cokerFittingIdeal C = Ideal.span {(diffMatrix C).det}`. -/
theorem cokerFittingIdeal_square_eq_span_det {Λ : Type u} [CommRing Λ] {r : ℕ} (C :
    PerfectIwasawaComplex Λ r r) : cokerFittingIdeal C = Ideal.span {(diffMatrix C).det} := by
  refine le_antisymm ?_ ?_
  · rw [cokerFittingIdeal, Ideal.span_le]
    rintro x ⟨cols, rfl⟩
    dsimp only
    by_cases hinj : Function.Injective cols
    · let σ : Equiv.Perm (Fin r) := Equiv.ofBijective cols (Finite.injective_iff_bijective.mp hinj)
      have hsub : (diffMatrix C).submatrix id cols = (diffMatrix C).submatrix id σ := rfl
      rw [hsub, Matrix.det_permute' σ (diffMatrix C)]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    · obtain ⟨a, b, hcols, hab⟩ := Function.not_injective_iff.mp hinj
      have h0 : ((diffMatrix C).submatrix id cols).det = 0 := Matrix.det_zero_of_column_eq hab
          (fun i ↦ by rw [Matrix.submatrix_apply, Matrix.submatrix_apply, hcols])
      rw [h0]
      exact Ideal.zero_mem _
  · rw [Ideal.span_singleton_le_iff_mem, ← Matrix.submatrix_id_id (diffMatrix C)]
    exact Ideal.subset_span ⟨id, rfl⟩

/-- Cramer-Fitting annihilator theorem: `Fitt₀(H²(C•)) ≤ ann_Λ(H²(C•))`. -/
theorem cokerFittingIdeal_le_annihilator {Λ : Type u} [CommRing Λ] {r₁ r₂ : ℕ} (C :
    PerfectIwasawaComplex Λ r₁ r₂) : cokerFittingIdeal C ≤ Module.annihilator Λ ((Fin r₂ → Λ) ⧸
    secondCohomologyRel C) := by
  rw [cokerFittingIdeal, Ideal.span_le]
  rintro d ⟨cols, rfl⟩
  rw [SetLike.mem_coe, Module.mem_annihilator]
  intro q
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (secondCohomologyRel C) q
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  let B : Matrix (Fin r₂) (Fin r₂) Λ := (diffMatrix C).submatrix id cols
  let w : Fin r₂ → Λ := B.adjugate.mulVec y
  refine ⟨fun j ↦ ∑ k : Fin r₂, if cols k = j then w k else 0, ?_⟩
  have hBw : B.mulVec w = B.det • y := by
    change B.mulVec (B.adjugate.mulVec y) = B.det • y
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate]
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
  rw [diff_apply_eq_mulVec, ← hBw]
  ext i
  simp only [Matrix.mulVec, dotProduct, B, Matrix.submatrix_apply, id_eq]
  rw [Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum Finset.univ _ (diffMatrix C i j),
    Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Over an integral domain `Λ`, `cokerFittingIdeal C ≠ ⊥` forces `H²(C•)` to be `Λ`-torsion. -/
theorem isTorsion_coker_of_fittingIdeal_ne_bot {Λ : Type u} [CommRing Λ] [IsDomain Λ] {r₁ r₂ : ℕ} (C
    : PerfectIwasawaComplex Λ r₁ r₂) (hne : cokerFittingIdeal C ≠ ⊥) : Module.IsTorsion Λ ((Fin r₂ →
    Λ) ⧸ secondCohomologyRel C) := by
  obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have ha_ann := cokerFittingIdeal_le_annihilator C ha_mem
  exact fun q ↦ ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha_ne⟩, Module.mem_annihilator.mp ha_ann q⟩
end EulerPoincareAndFitting
/-! ### 3. Odd Complex Conjugation on Rank-Two Galois Lattices and Kato's Proposition 12.4 -/
section OddGaloisInvolution
/-- Concrete rank-two Galois representation lattice `(Fin 2 → R)` with endomorphism `conj`. -/
structure GaloisConjugationLattice (R : Type u) [CommRing R] where
  /-- The complex-conjugation operator `c : (Fin 2 → R) →ₗ[R] (Fin 2 → R)`. -/
  conj : (Fin 2 → R) →ₗ[R] (Fin 2 → R)

/-- Predicate asserting that `L.conj` is an involution (`c ∘ c = id`). -/
def IsConjugationInvolution {R : Type u} [CommRing R] (L : GaloisConjugationLattice R) : Prop :=
  L.conj ∘ₗ L.conj = LinearMap.id

/-- Plus eigenspace `T_f^{c = +1} = ker(c - id)` of complex conjugation on `(Fin 2 → R)`. -/
def plusEigenspace {R : Type u} [CommRing R] (L : GaloisConjugationLattice R) : Submodule R (Fin 2 →
    R) := LinearMap.ker (L.conj - .id)

/-- Minus eigenspace `T_f^{c = -1} = ker(c + id)` of complex conjugation on `(Fin 2 → R)`. -/
def minusEigenspace {R : Type u} [CommRing R] (L : GaloisConjugationLattice R) : Submodule R (Fin 2
    → R) := LinearMap.ker (L.conj + .id)

/-- Membership in `plusEigenspace L` is `L.conj v = v`. -/
@[scoped simp] theorem mem_plusEigenspace_iff {R : Type u} [CommRing R] (L :
    GaloisConjugationLattice R) (v : Fin 2 → R) : v ∈ plusEigenspace L ↔ L.conj v = v := by
  rw [plusEigenspace, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]

/-- Membership in `minusEigenspace L` is `L.conj v = -v`. -/
@[scoped simp] theorem mem_minusEigenspace_iff {R : Type u} [CommRing R] (L :
    GaloisConjugationLattice R) (v : Fin 2 → R) : v ∈ minusEigenspace L ↔ L.conj v = -v := by
  rw [minusEigenspace, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
    add_eq_zero_iff_eq_neg]

/-- Plus-eigenspace operator `(1 + c)/2` defined using `Ring.inverse (2 : R)`. -/
noncomputable def plusEigenProj {R : Type u} [CommRing R] (L : GaloisConjugationLattice R) : (Fin 2
    → R) →ₗ[R] (Fin 2 → R) := Ring.inverse (2 : R) • (LinearMap.id + L.conj)

/-- Minus-eigenspace operator `(1 - c)/2` defined using `Ring.inverse (2 : R)`. -/
noncomputable def minusEigenProj {R : Type u} [CommRing R] (L : GaloisConjugationLattice R) : (Fin 2
    → R) →ₗ[R] (Fin 2 → R) := Ring.inverse (2 : R) • (LinearMap.id - L.conj)

/-- When `2` is a unit in `R`, `plusEigenProj L + minusEigenProj L = LinearMap.id`. -/
theorem plusEigenProj_add_minusEigenProj {R : Type u} [CommRing R] (L : GaloisConjugationLattice R)
    (h2 : IsUnit (2 : R)) : plusEigenProj L + minusEigenProj L = LinearMap.id :=
  LinearMap.ext fun v ↦ funext fun i ↦ by
    simp only [plusEigenProj, minusEigenProj, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, LinearMap.id_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul]
    linear_combination v i * Ring.inverse_mul_cancel (2 : R) h2

/-- Idempotence `(minusEigenProj L)² = minusEigenProj L` when `c² = id` and `IsUnit (2 : R)`. -/
theorem minusEigenProj_comp_self {R : Type u} [CommRing R] (L : GaloisConjugationLattice R) (hinv :
    IsConjugationInvolution L) (h2 : IsUnit (2 : R)) : minusEigenProj L ∘ₗ minusEigenProj L =
    minusEigenProj L :=
  LinearMap.ext fun v ↦ funext fun i ↦ by
    have hcv : L.conj (L.conj v) = v := LinearMap.congr_fun hinv v
    simp only [minusEigenProj, LinearMap.comp_apply, map_smul, map_sub, LinearMap.smul_apply,
      LinearMap.sub_apply, LinearMap.id_apply, hcv, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have h2i := Ring.inverse_mul_cancel (2 : R) h2
    linear_combination Ring.inverse (2 : R) * (v i - L.conj v i) * h2i

/-- When `c² = id` and `IsUnit (2 : R)`, `range (minusEigenProj L) = minusEigenspace L`. -/
theorem range_minusEigenProj {R : Type u} [CommRing R] (L : GaloisConjugationLattice R) (hinv :
    IsConjugationInvolution L) (h2 : IsUnit (2 : R)) : LinearMap.range (minusEigenProj L) =
    minusEigenspace L := by
  ext w
  rw [LinearMap.mem_range, mem_minusEigenspace_iff]
  refine ⟨?_, fun hw ↦ ⟨w, funext fun i ↦ ?_⟩⟩
  · rintro ⟨v, rfl⟩
    have hcv : L.conj (L.conj v) = v := LinearMap.congr_fun hinv v
    ext i
    simp only [minusEigenProj, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
      map_smul, map_sub, hcv, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
    ring
  · simp only [minusEigenProj, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
      hw, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
    linear_combination w i * Ring.inverse_mul_cancel (2 : R) h2

/-- When `IsUnit (2 : R)`, `ker (minusEigenProj L) = plusEigenspace L`. -/
theorem ker_minusEigenProj {R : Type u} [CommRing R] (L : GaloisConjugationLattice R) (h2 : IsUnit
    (2 : R)) : LinearMap.ker (minusEigenProj L) = plusEigenspace L := by
  ext v
  rw [LinearMap.mem_ker, mem_plusEigenspace_iff]
  refine ⟨fun hv ↦ funext fun i ↦ ?_, fun hv ↦ funext fun i ↦ ?_⟩
  · have hi : Ring.inverse (2 : R) * (v i - L.conj v i) = 0 := by
      simpa only [minusEigenProj, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
        Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul] using congrFun hv i
    linear_combination (v i - L.conj v i) * Ring.mul_inverse_cancel (2 : R) h2 - 2 * hi
  · simp only [minusEigenProj, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
      hv, sub_self, smul_zero, Pi.zero_apply]

/-- When `c² = id` and `IsUnit (2 : R)`, `plusEigenspace L` and `minusEigenspace L` split `R²`. -/
theorem isCompl_eigenspaces {R : Type u} [CommRing R] (L : GaloisConjugationLattice R) (hinv :
    IsConjugationInvolution L) (h2 : IsUnit (2 : R)) : IsCompl (plusEigenspace L) (minusEigenspace
    L) := by
  refine IsCompl.of_eq (eq_bot_iff.mpr ?_) (eq_top_iff.mpr ?_)
  · rintro v ⟨hp, hm⟩
    change v ∈ plusEigenspace L at hp
    change v ∈ minusEigenspace L at hm
    rw [mem_plusEigenspace_iff] at hp
    rw [mem_minusEigenspace_iff] at hm
    have h2v : (2 : R) • v = 0 := funext fun i ↦ by
      have hi : v i = -(v i) := by
        simpa only [Pi.neg_apply] using (congrFun hp i).symm.trans (congrFun hm i)
      simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      linear_combination hi
    calc v = (Ring.inverse (2 : R) * 2) • v := by rw [Ring.inverse_mul_cancel (2 : R) h2, one_smul]
      _ = Ring.inverse (2 : R) • ((2 : R) • v) := mul_smul _ _ _
      _ = 0 := by rw [h2v, smul_zero]
  · intro v _
    have hsum : plusEigenProj L v + minusEigenProj L v = v := by
      simpa only [LinearMap.add_apply, LinearMap.id_apply] using LinearMap.congr_fun
        (plusEigenProj_add_minusEigenProj L h2) v
    rw [← hsum]
    refine Submodule.add_mem_sup ?_ ?_
    · rw [mem_plusEigenspace_iff]
      have hcv : L.conj (L.conj v) = v := LinearMap.congr_fun hinv v
      ext i
      simp only [plusEigenProj, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
        map_smul, map_add, hcv, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    · rw [← range_minusEigenProj L hinv h2]
      exact ⟨v, rfl⟩

/-- Pointwise non-scalarity of `minusEigenProj L` over a domain `R` with `IsUnit (2 : R)` and
nontrivial eigenspaces. -/
theorem exists_minusEigenProj_ne_smul {R : Type u} [CommRing R] [IsDomain R]
    (L : GaloisConjugationLattice R) (hinv : IsConjugationInvolution L) (h2 : IsUnit (2 : R))
    (hp : plusEigenspace L ≠ ⊥) (hm : minusEigenspace L ≠ ⊥) (a : R) :
    ∃ x : Fin 2 → R, minusEigenProj L x ≠ a • x := by
  by_contra h_all
  push Not at h_all
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
  have hw_ker : minusEigenProj L w = 0 := by rwa [← LinearMap.mem_ker, ker_minusEigenProj L h2]
  have ha_w : a • w = 0 := (h_all w).symm.trans hw_ker
  have ha_zero : a = 0 := (smul_eq_zero.mp ha_w).resolve_right hw_ne
  rw [← range_minusEigenProj L hinv h2] at hv_mem
  obtain ⟨u, rfl⟩ := hv_mem
  have hv_idem : minusEigenProj L (minusEigenProj L u) = minusEigenProj L u :=
    LinearMap.congr_fun (minusEigenProj_comp_self L hinv h2) u
  have hv0 : minusEigenProj L (minusEigenProj L u) = 0 := by
    rw [h_all (minusEigenProj L u), ha_zero, zero_smul]
  exact hv_ne (hv_idem.symm.trans hv0)

/-- Predicate that `L` is an odd rank-two Galois conjugation lattice (`rk R T^{c = ±1} = 1`). -/
def IsOddGaloisLattice {R : Type u} [CommRing R] (L : GaloisConjugationLattice R) : Prop :=
  IsConjugationInvolution L ∧ Module.rank R (plusEigenspace L) = 1 ∧
    Module.rank R (minusEigenspace L) = 1

/-- Canonical swap complex-conjugation lattice `(x₀, x₁) ↦ (x₁, x₀)` on `(Fin 2 → R)`. -/
def swapConjugationLattice (R : Type u) [CommRing R] : GaloisConjugationLattice R where
  conj := LinearMap.pi fun i ↦ if (i : ℕ) = 0 then LinearMap.proj 1 else LinearMap.proj 0

/-- The swap operator on `swapConjugationLattice R` satisfies `c² = id`. -/
theorem isConjugationInvolution_swap (R : Type u) [CommRing R] : IsConjugationInvolution
    (swapConjugationLattice R) :=
  LinearMap.ext fun _ ↦ funext fun i ↦ by
    fin_cases i
    all_goals rfl

/-- Pointwise non-scalarity of `minusEigenProj (swapConjugationLattice R)` when `IsUnit (2 : R)`. -/
theorem exists_minusEigenProj_swap_ne_smul {R : Type u} [CommRing R] [Nontrivial R]
    (h2 : IsUnit (2 : R)) (a : R) :
    ∃ v : Fin 2 → R, minusEigenProj (swapConjugationLattice R) v ≠ a • v := by
  refine ⟨Pi.single 0 (1 : R), fun h_eq ↦ ?_⟩
  have h_app := congrFun h_eq 1
  have h_ne : (1 : Fin 2) ≠ 0 := fun hc ↦ Nat.one_ne_zero (congrArg Fin.val hc)
  rw [Pi.smul_apply, Pi.single_eq_of_ne h_ne, smul_zero] at h_app
  simp only [minusEigenProj, swapConjugationLattice, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.id_apply, LinearMap.pi_apply, LinearMap.proj_apply, Pi.smul_apply, Pi.sub_apply,
    Fin.val_one, Nat.one_ne_zero, ↓reduceIte, Pi.single_eq_of_ne h_ne, Pi.single_eq_same,
    zero_sub, smul_eq_mul, mul_neg, mul_one, neg_eq_zero] at h_app
  have h_inv : Ring.inverse (2 : R) * 2 = 1 := Ring.inverse_mul_cancel (2 : R) h2
  rw [h_app, zero_mul] at h_inv
  exact zero_ne_one h_inv

/-- Diagonal basis vector `(1, 1)` generating `plusEigenspace (swapConjugationLattice R)`. -/
def swapPlusGen (R : Type u) [CommRing R] : Fin 2 → R := fun _ ↦ 1

/-- Anti-diagonal basis vector `(1, -1)` generating `minusEigenspace (swapConjugationLattice R)`. -/
def swapMinusGen (R : Type u) [CommRing R] : Fin 2 → R := fun i ↦ if (i : ℕ) = 0 then 1 else -1

/-- The `+1` eigenspace of `swapConjugationLattice R` is spanned by `swapPlusGen R = (1, 1)`. -/
theorem plusEigenspace_swap_eq_span (R : Type u) [CommRing R] : plusEigenspace
    (swapConjugationLattice R) = Submodule.span R {swapPlusGen R} := by
  ext v
  rw [mem_plusEigenspace_iff, Submodule.mem_span_singleton]
  refine ⟨fun hv ↦ ⟨v 0, funext fun i ↦ ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  · have h01 : v 1 = v 0 := congrFun hv 0
    fin_cases i
    all_goals simp [swapPlusGen, h01]
  · subst hc
    ext i
    fin_cases i
    all_goals simp [swapConjugationLattice, swapPlusGen]

/-- The `-1` eigenspace of `swapConjugationLattice R` is spanned by `swapMinusGen R = (1, -1)`. -/
theorem minusEigenspace_swap_eq_span (R : Type u) [CommRing R] : minusEigenspace
    (swapConjugationLattice R) = Submodule.span R {swapMinusGen R} := by
  ext v
  rw [mem_minusEigenspace_iff, Submodule.mem_span_singleton]
  refine ⟨fun hv ↦ ⟨v 0, funext fun i ↦ ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  · have h01 : v 1 = -v 0 := congrFun hv 0
    fin_cases i
    all_goals simp [swapMinusGen, h01]
  · subst hc
    ext i
    fin_cases i
    all_goals simp [swapConjugationLattice, swapMinusGen]

/-- The diagonal generator `swapPlusGen R = (1, 1)` belongs to `plusEigenspace`. -/
theorem swapPlusGen_mem (R : Type u) [CommRing R] :
    swapPlusGen R ∈ plusEigenspace (swapConjugationLattice R) :=
  (plusEigenspace_swap_eq_span R).symm.le (Submodule.subset_span rfl)

/-- Bijectivity of scalar-span map `R →ₗ[R] plusEigenspace (swapConjugationLattice R)`. -/
theorem swapPlus_bijective (R : Type u) [CommRing R] :
    Function.Bijective (LinearMap.toSpanSingleton R (plusEigenspace (swapConjugationLattice R))
      ⟨swapPlusGen R, swapPlusGen_mem R⟩) :=
  ⟨fun _ _ hab ↦ by simpa [swapPlusGen] using congrFun (congrArg Subtype.val hab) 0,
   fun ⟨v, hv⟩ ↦ by
     obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ((plusEigenspace_swap_eq_span R).le hv)
     exact ⟨r, rfl⟩⟩

/-- Linear equivalence `R ≃ₗ[R] plusEigenspace (swapConjugationLattice R)` sending `1 ↦ (1, 1)`. -/
noncomputable def swapPlusEquiv (R : Type u) [CommRing R] : R ≃ₗ[R] plusEigenspace
    (swapConjugationLattice R) :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton R (plusEigenspace (swapConjugationLattice R))
    ⟨swapPlusGen R, swapPlusGen_mem R⟩) (swapPlus_bijective R)

/-- Evaluating `swapPlusEquiv R` at `1` yields `swapPlusGen R`. -/
@[scoped simp] theorem swapPlusEquiv_apply_one (R : Type u) [CommRing R] : (swapPlusEquiv R 1 : Fin
    2 → R) = swapPlusGen R := one_smul R (swapPlusGen R)

/-- The anti-diagonal generator `swapMinusGen R = (1, -1)` belongs to `minusEigenspace`. -/
theorem swapMinusGen_mem (R : Type u) [CommRing R] :
    swapMinusGen R ∈ minusEigenspace (swapConjugationLattice R) :=
  (minusEigenspace_swap_eq_span R).symm.le (Submodule.subset_span rfl)

/-- Bijectivity of scalar-span map `R →ₗ[R] minusEigenspace (swapConjugationLattice R)`. -/
theorem swapMinus_bijective (R : Type u) [CommRing R] :
    Function.Bijective (LinearMap.toSpanSingleton R (minusEigenspace (swapConjugationLattice R))
      ⟨swapMinusGen R, swapMinusGen_mem R⟩) :=
  ⟨fun _ _ hab ↦ by simpa [swapMinusGen] using congrFun (congrArg Subtype.val hab) 0,
   fun ⟨v, hv⟩ ↦ by
     obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ((minusEigenspace_swap_eq_span R).le hv)
     exact ⟨r, rfl⟩⟩

/-- Linear equivalence `R ≃ₗ[R] minusEigenspace (swapConjugationLattice R)` (`1 ↦ (1, -1)`). -/
noncomputable def swapMinusEquiv (R : Type u) [CommRing R] : R ≃ₗ[R] minusEigenspace
    (swapConjugationLattice R) :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton R (minusEigenspace (swapConjugationLattice R))
    ⟨swapMinusGen R, swapMinusGen_mem R⟩) (swapMinus_bijective R)

/-- Evaluating `swapMinusEquiv R` at `1` yields `swapMinusGen R`. -/
@[scoped simp] theorem swapMinusEquiv_apply_one (R : Type u) [CommRing R] : (swapMinusEquiv R 1 :
    Fin 2 → R) = swapMinusGen R := one_smul R (swapMinusGen R)

/-- Over any commutative ring `R` with `StrongRankCondition R`, `swapConjugationLattice R` is odd.
-/
theorem isOddGaloisLattice_swap (R : Type u) [CommRing R] [StrongRankCondition R] :
    IsOddGaloisLattice (swapConjugationLattice R) := by
  refine ⟨isConjugationInvolution_swap R, ?_, ?_⟩
  · rw [← (swapPlusEquiv R).rank_eq, Module.rank_self]
  · rw [← (swapMinusEquiv R).rank_eq, Module.rank_self]

/-- Compatibility predicate recording Tate's global Euler-Poincaré formula `r₁ = r₂ + rk T^{c=-1}`.
-/
def HasOddEulerPoincare {R : Type u} [CommRing R] {Λ : Type v} [CommRing Λ] {r₁ r₂ : ℕ} (L :
    GaloisConjugationLattice R) (C : PerfectIwasawaComplex Λ r₁ r₂) : Prop :=
  IsOddGaloisLattice L ∧
    (r₁ : Cardinal.{u}) = (r₂ : Cardinal.{u}) + Module.rank R (minusEigenspace L) ∧
    Module.rank Λ (firstCohomology C) ≤ (r₁ : Cardinal.{v})

/-- Under `IsOddGaloisLattice L` over a domain `Λ`, `HasOddEulerPoincare L C ↔ r₁ = r₂ + 1`. -/
theorem hasOddEulerPoincare_iff_succ {R : Type u} [CommRing R] {Λ : Type v} [CommRing Λ] [IsDomain
    Λ] {r₁ r₂ : ℕ} (L : GaloisConjugationLattice R) (C : PerfectIwasawaComplex Λ r₁ r₂) (hodd :
    IsOddGaloisLattice L) : HasOddEulerPoincare L C ↔ r₁ = r₂ + 1 := by
  refine ⟨fun ⟨_, hrk, _⟩ ↦ ?_, fun h_eq ↦ ⟨hodd, ?_, ?_⟩⟩
  · rw [hodd.2.2] at hrk
    exact_mod_cast hrk
  · rw [hodd.2.2, h_eq]
    push_cast
    rfl
  · simpa only [rank_fin_fun] using Submodule.rank_le (firstCohomology C)

/-- Any `(r + 1) × r` complex over a domain `Λ` satisfies `HasOddEulerPoincare` for swap `R`. -/
theorem hasOddEulerPoincare_swap_succ (R : Type u) [CommRing R] [StrongRankCondition R] {Λ : Type v}
    [CommRing Λ] [IsDomain Λ] {r : ℕ} (C : PerfectIwasawaComplex Λ (r + 1) r) : HasOddEulerPoincare
    (swapConjugationLattice R) C :=
  (hasOddEulerPoincare_iff_succ (swapConjugationLattice R) C (isOddGaloisLattice_swap R)).mpr rfl

private theorem exists_nonzero_minor_of_surjective_field {K : Type u} [Field K] {r : ℕ}
    (M : Matrix (Fin r) (Fin (r + 1)) K) (hsurj : Function.Surjective (Matrix.mulVecLin M)) :
    ∃ cols : Fin r → Fin (r + 1), (M.submatrix id cols).det ≠ 0 := by
  induction r with
  | zero => exact ⟨Fin.castSucc, by simp⟩
  | succ r ih =>
    obtain ⟨v0, hv0⟩ := hsurj (Pi.single 0 (1 : K))
    have hrow0 : ∃ j₀ : Fin (r + 2), M 0 j₀ ≠ 0 := by
      by_contra h_all
      push Not at h_all
      have h0 : (Matrix.mulVecLin M v0) 0 = 0 := by simp [Matrix.mulVec, dotProduct, h_all]
      rw [hv0, Pi.single_eq_same] at h0
      exact one_ne_zero h0
    obtain ⟨j₀, hj₀⟩ := hrow0
    let invPivot : K := (M 0 j₀)⁻¹
    let M' : Matrix (Fin r) (Fin (r + 1)) K := Matrix.of fun i k ↦
      M i.succ (j₀.succAbove k) - M i.succ j₀ * invPivot * M 0 (j₀.succAbove k)
    have hsurj' : Function.Surjective (Matrix.mulVecLin M') := fun y ↦ by
      obtain ⟨x, hx⟩ := hsurj (Fin.cons 0 y)
      refine ⟨fun k ↦ x (j₀.succAbove k), funext fun i ↦ ?_⟩
      have hx0 : M 0 j₀ * x j₀ +
          ∑ k : Fin (r + 1), M 0 (j₀.succAbove k) * x (j₀.succAbove k) = 0 := by
        have h_eq0 := congrFun hx 0
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.cons_zero] at h_eq0
        rwa [Fin.sum_univ_succAbove _ j₀] at h_eq0
      have hxj₀ : x j₀ =
          (-invPivot) * ∑ k : Fin (r + 1), M 0 (j₀.succAbove k) * x (j₀.succAbove k) := by
        linear_combination -x j₀ * inv_mul_cancel₀ hj₀ + invPivot * hx0
      have hxi := congrFun hx i.succ
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.cons_succ] at hxi
      rw [Fin.sum_univ_succAbove _ j₀, hxj₀] at hxi
      simp only [M', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib, show ∑ k : Fin (r + 1),
          M i.succ j₀ * invPivot * M 0 (j₀.succAbove k) * x (j₀.succAbove k) =
          ∑ k : Fin (r + 1), M i.succ j₀ * invPivot *
            (M 0 (j₀.succAbove k) * x (j₀.succAbove k)) from
            Finset.sum_congr rfl fun k _ ↦ by ring, ← Finset.mul_sum]
      linear_combination hxi
    obtain ⟨cols', hdet'⟩ := ih M' hsurj'
    let cols : Fin (r + 1) → Fin (r + 2) := Fin.cons j₀ (fun k ↦ j₀.succAbove (cols' k))
    refine ⟨cols, ?_⟩
    let B : Matrix (Fin (r + 1)) (Fin (r + 1)) K := M.submatrix id cols
    let L : Matrix (Fin (r + 1)) (Fin (r + 1)) K := Matrix.of fun a b ↦
      Fin.cases (fun col ↦ Fin.cases 1 (fun _ ↦ 0) col)
        (fun i col ↦ Fin.cases ((-B i.succ 0) * invPivot) (fun m ↦ if i = m then 1 else 0) col) a b
    have hL_det : L.det = 1 := by
      rw [Matrix.det_succ_row_zero L, Fin.sum_univ_succ]
      have htail : ∑ m : Fin r, (-1 : K) ^ (m.succ : ℕ) * (L 0 m.succ) *
          (L.submatrix Fin.succ m.succ.succAbove).det = 0 :=
        Finset.sum_eq_zero fun m _ ↦ by simp [L]
      have hL_sub : L.submatrix Fin.succ Fin.succ = (1 : Matrix (Fin r) (Fin r) K) := by
        ext i m
        simp [L, Matrix.one_apply]
      rw [htail, add_zero, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, hL_sub,
        Matrix.det_one]
      simp [L]
    have hLB_col0 : ∀ i : Fin r, (L * B) i.succ 0 = 0 := fun i ↦ by
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      simp only [L, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      change ((-B i.succ 0) * invPivot) * M 0 j₀ + B i.succ 0 = 0
      linear_combination (-B i.succ 0) * inv_mul_cancel₀ hj₀
    have hLB_00 : (L * B) 0 0 = M 0 j₀ := by
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      simp [L, B, cols]
    have hLB_sub : (L * B).submatrix Fin.succ Fin.succ = M'.submatrix id cols' := by
      ext i k
      simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, Fin.sum_univ_succ, L, B, M', cols,
        Matrix.of_apply, Fin.cases_succ, Fin.cases_zero, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Fin.cons_zero, Fin.cons_succ]
      ring
    have hLB_det : (L * B).det = M 0 j₀ * (M'.submatrix id cols').det := by
      rw [Matrix.det_succ_column_zero (L * B), Fin.sum_univ_succ]
      have htail : ∑ i : Fin r, (-1 : K) ^ (i.succ : ℕ) * ((L * B) i.succ 0) *
          ((L * B).submatrix i.succ.succAbove Fin.succ).det = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hLB_col0 i, mul_zero, zero_mul]
      rw [htail, add_zero, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, hLB_00, hLB_sub]
    rw [Matrix.det_mul, hL_det, one_mul] at hLB_det
    rw [show M.submatrix id cols = B from rfl, hLB_det]
    exact mul_ne_zero hj₀ hdet'

/-- Kato's Proposition 12.4 rank-torsion equivalence: `rk_Λ H¹(C•) = 1 ↔ IsTorsion Λ H²(C•)`. -/
theorem kato_prop_12_4_rank_one_iff_isTorsion {Λ : Type u} [CommRing Λ] [IsDomain Λ] {r : ℕ} (C :
    PerfectIwasawaComplex Λ (r + 1) r) : Module.rank Λ (firstCohomology C) = 1 ↔ Module.IsTorsion Λ
    ((Fin r → Λ) ⧸ secondCohomologyRel C) := by
  rw [isTorsion_iff_rank_eq_zero]
  obtain ⟨n₁, n₂, hn₁, hn₂, h_int⟩ := exists_nat_ranks_eulerPoincare C
  rw [hn₁, hn₂]
  have h1 : ((n₁ : Cardinal.{u}) = 1) ↔ n₁ = 1 := by exact_mod_cast Iff.rfl
  have h0 : ((n₂ : Cardinal.{u}) = 0) ↔ n₂ = 0 := by exact_mod_cast Iff.rfl
  rw [h1, h0]
  omega

/-- For `(r + 1) × r` complexes over a domain `Λ`, `H²(C•)` is `Λ`-torsion iff `Fitt₀(H²) ≠ ⊥`. -/
theorem isTorsion_coker_iff_fittingIdeal_ne_bot {Λ : Type u} [CommRing Λ] [IsDomain Λ] {r : ℕ} (C :
    PerfectIwasawaComplex Λ (r + 1) r) : Module.IsTorsion Λ ((Fin r → Λ) ⧸ secondCohomologyRel C) ↔
    cokerFittingIdeal C ≠ ⊥ := by
  refine ⟨fun htors ↦ ?_, isTorsion_coker_of_fittingIdeal_ne_bot C⟩
  let K := FractionRing Λ
  let AK : Matrix (Fin r) (Fin (r + 1)) K := (diffMatrix C).map (algebraMap Λ K)
  have hsurj : Function.Surjective (Matrix.mulVecLin AK) := fun y ↦ by
    have hy_basis : y = ∑ i : Fin r, y i • Pi.single i (1 : K) := by
      ext m
      simp [Pi.single_apply]
    choose s hs_eq using fun i : Fin r ↦ @htors (secondCohomologyMk C (Pi.single i 1))
    have hs_mem : ∀ i : Fin r, ∃ x : Fin (r + 1) → Λ, C.diff x = (s i : Λ) • Pi.single i 1 := by
      intro i
      have hi := hs_eq i
      rwa [Submonoid.smul_def, ← map_smul, ← LinearMap.mem_ker, ker_secondCohomologyMk] at hi
    choose x hx using hs_mem
    let w : Fin r → (Fin (r + 1) → K) := fun i j ↦ (algebraMap Λ K (s i : Λ))⁻¹ * algebraMap Λ K (x
      i j)
    refine ⟨∑ i : Fin r, y i • w i, ?_⟩
    rw [map_sum]
    conv_rhs => rw [hy_basis]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
    refine congrArg (fun v : Fin r → K ↦ y i • v) (funext fun m ↦ ?_)
    have hs_ne : algebraMap Λ K (s i : Λ) ≠ 0 := fun h0 ↦ mem_nonZeroDivisors_iff_ne_zero.mp (s i).2
      ((injective_iff_map_eq_zero (algebraMap Λ K)).mp (IsFractionRing.injective Λ K) _ h0)
    have hxm := congrFun (hx i) m
    rw [diff_apply_eq_mulVec] at hxm
    have hxmK := congrArg (algebraMap Λ K) hxm
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Pi.smul_apply, Pi.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero] at hxmK
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, AK, w, Matrix.map_apply,
      Pi.single_apply]
    calc ∑ j : Fin (r + 1), algebraMap Λ K (diffMatrix C m j) *
          ((algebraMap Λ K (s i : Λ))⁻¹ * algebraMap Λ K (x i j))
        = (algebraMap Λ K (s i : Λ))⁻¹ *
            ∑ j : Fin (r + 1), algebraMap Λ K (diffMatrix C m j) * algebraMap Λ K (x i j) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = if m = i then 1 else 0 := by
          rw [hxmK]
          split_ifs
          · exact inv_mul_cancel₀ hs_ne
          · simp
  obtain ⟨cols, hdetK⟩ := exists_nonzero_minor_of_surjective_field AK hsurj
  have hdetΛ : ((diffMatrix C).submatrix id cols).det ≠ 0 := fun h0 ↦ hdetK (by
    have hmap : (AK.submatrix id cols).det = algebraMap Λ K (((diffMatrix C).submatrix id cols).det)
      := by
      simp [Matrix.det_apply', AK, Matrix.submatrix_apply]
    rw [hmap, h0, map_zero])
  exact fun hbot ↦ hdetΛ (Ideal.mem_bot.mp (hbot.le (Ideal.subset_span ⟨cols, rfl⟩)))

/-- Kato's Proposition 12.4 Fitting-ideal equivalence: `Fitt₀(H²) ≠ ⊥ ↔ rk_Λ H¹(C•) = 1`. -/
theorem kato_prop_12_4_fittingIdeal_iff_rank_one {Λ : Type u} [CommRing Λ] [IsDomain Λ] {r : ℕ} (C :
    PerfectIwasawaComplex Λ (r + 1) r) : cokerFittingIdeal C ≠ ⊥ ↔ Module.rank Λ (firstCohomology C)
    = 1 := by
  rw [← isTorsion_coker_iff_fittingIdeal_ne_bot, kato_prop_12_4_rank_one_iff_isTorsion]

/-- Global odd-Galois form of Kato's Proposition 12.4 under `HasOddEulerPoincare L C`. -/
theorem kato_prop_12_4_odd_galois {R : Type u} [CommRing R] {Λ : Type v} [CommRing Λ] [IsDomain Λ]
    {r₁ r₂ : ℕ} (L : GaloisConjugationLattice R) (C : PerfectIwasawaComplex Λ r₁ r₂) (hodd_ep :
    HasOddEulerPoincare L C) : Module.IsTorsion Λ ((Fin r₂ → Λ) ⧸ secondCohomologyRel C) ↔
    Module.rank Λ (firstCohomology C) = 1 := by
  have hr : r₁ = r₂ + 1 := (hasOddEulerPoincare_iff_succ L C hodd_ep.1).mp hodd_ep
  subst hr
  exact (kato_prop_12_4_rank_one_iff_isTorsion C).symm
end OddGaloisInvolution
/-! ### 4. Cramer-Adjugate Syzygy Basis, UFD Divided Minors, and Double-Dual Reflexivity -/
section CramerAndReflexivity
/-- The `j`-th maximal `r × r` minor of an `(r + 1) × r` complex `C`, deleting column `j`. -/
def maximalMinor {Λ : Type u} [CommRing Λ] {r : ℕ} (C : PerfectIwasawaComplex Λ (r + 1) r) (j : Fin
    (r + 1)) : Λ := ((diffMatrix C).submatrix id j.succAbove).det

/-- Alternating signed maximal-minor Cramer vector `z_Cramer(C) : Fin (r + 1) → Λ`. -/
def cramerVector {Λ : Type u} [CommRing Λ] {r : ℕ} (C : PerfectIwasawaComplex Λ (r + 1) r) : Fin (r
    + 1) → Λ := fun j ↦ (-1 : Λ) ^ (j : ℕ) * maximalMinor C j

/-- Laplace-expansion syzygy law `C.diff (cramerVector C) = 0` for any `(r + 1) × r` complex `C`. -/
theorem diff_cramerVector_eq_zero {Λ : Type u} [CommRing Λ] {r : ℕ} (C : PerfectIwasawaComplex Λ (r
    + 1) r) : C.diff (cramerVector C) = 0 := by
  rw [diff_apply_eq_mulVec]
  ext i₀
  let B : Matrix (Fin (r + 1)) (Fin (r + 1)) Λ := Matrix.of fun a b ↦ Fin.cases (diffMatrix C i₀)
    (fun i ↦ diffMatrix C i) a b
  have hB_lap := Matrix.det_succ_row_zero B
  rw [Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i₀) rfl] at hB_lap
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, cramerVector, maximalMinor]
  rw [hB_lap]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : B.submatrix Fin.succ j.succAbove = (diffMatrix C).submatrix id j.succAbove := by
    ext k m
    simp [B]
  change diffMatrix C i₀ j * ((-1 : Λ) ^ (j : ℕ) * ((diffMatrix C).submatrix id j.succAbove).det) =
    (-1 : Λ) ^ (j : ℕ) * diffMatrix C i₀ j * (B.submatrix Fin.succ j.succAbove).det
  rw [hsub]
  ring

/-- The signed maximal-minor vector `cramerVector C` lies in `firstCohomology C`. -/
theorem cramerVector_mem_firstCohomology {Λ : Type u} [CommRing Λ] {r : ℕ} (C :
    PerfectIwasawaComplex Λ (r + 1) r) : cramerVector C ∈ firstCohomology C :=
  diff_cramerVector_eq_zero C

/-- Bundled Cramer cohomology class in `firstCohomology C`. -/
def cramerClass {Λ : Type u} [CommRing Λ] {r : ℕ} (C : PerfectIwasawaComplex Λ (r + 1) r) :
    firstCohomology C := ⟨cramerVector C, cramerVector_mem_firstCohomology C⟩

/-- For an `(r + 1) × r` complex `C`, `cokerFittingIdeal C` is generated by `maximalMinor C`. -/
theorem cokerFittingIdeal_eq_span_maximalMinor {Λ : Type u} [CommRing Λ] {r : ℕ} (C :
    PerfectIwasawaComplex Λ (r + 1) r) : cokerFittingIdeal C = Ideal.span (Set.range (maximalMinor
    C)) := by
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro d ⟨cols, rfl⟩
    dsimp only
    by_cases hinj : Function.Injective cols
    · have hcard : (Finset.univ.image cols).card < (Finset.univ : Finset (Fin (r + 1))).card := by
        rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_fin, Finset.card_fin]
        omega
      obtain ⟨j, _, hj_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      have h_ne : ∀ k : Fin r, cols k ≠ j := fun k hk ↦ hj_not (Finset.mem_image.mpr ⟨k,
        Finset.mem_univ k, hk⟩)
      choose g hg using fun k : Fin r ↦ Fin.exists_succAbove_eq (h_ne k)
      have hginj : Function.Injective g := fun a b hab ↦ hinj (by rw [← hg a, ← hg b, hab])
      let σ : Equiv.Perm (Fin r) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
      have hsub : (diffMatrix C).submatrix id cols = ((diffMatrix C).submatrix id
        j.succAbove).submatrix id σ := by
        ext i k
        simp [σ, hg]
      rw [hsub, Matrix.det_permute' σ ((diffMatrix C).submatrix id j.succAbove)]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
    · obtain ⟨a, b, hcols, hab⟩ := Function.not_injective_iff.mp hinj
      rw [Matrix.det_zero_of_column_eq hab
        (fun i ↦ by rw [Matrix.submatrix_apply, Matrix.submatrix_apply, hcols])]
      exact Ideal.zero_mem _
  · rintro d ⟨j, rfl⟩
    exact Ideal.subset_span ⟨j.succAbove, rfl⟩

/-- `cokerFittingIdeal C` coincides with `Ideal.span (Set.range (cramerVector C))`. -/
theorem cokerFittingIdeal_eq_span_cramerVector {Λ : Type u} [CommRing Λ] {r : ℕ} (C :
    PerfectIwasawaComplex Λ (r + 1) r) : cokerFittingIdeal C = Ideal.span (Set.range (cramerVector
    C)) := by
  rw [cokerFittingIdeal_eq_span_maximalMinor]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro d ⟨j, rfl⟩
    have hsign : maximalMinor C j = (-1 : Λ) ^ (j : ℕ) * cramerVector C j := by
      rw [cramerVector, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    rw [hsign]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  · rintro d ⟨j, rfl⟩
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

/-- Universal Cramer cross-multiplication syzygy identity `z_k * x_j = x_k * z_j` on `H¹(C•)`. -/
theorem cramerVector_mul_eq_mul {Λ : Type u} [CommRing Λ] [IsDomain Λ] {r : ℕ} (C :
    PerfectIwasawaComplex Λ (r + 1) r) {x : Fin (r + 1) → Λ} (hx : x ∈ firstCohomology C) (k j : Fin
    (r + 1)) : cramerVector C k * x j = x k * cramerVector C j := by
  by_cases hx0 : x = 0
  · subst hx0
    simp
  · obtain ⟨m₀, hm₀⟩ := Function.ne_iff.mp hx0
    let r0 : Fin (r + 1) → Λ := fun m ↦ (if m = k then x j else 0) - (if m = j then x k else 0)
    let B : Matrix (Fin (r + 1)) (Fin (r + 1)) Λ := Matrix.of fun a b ↦ Fin.cases r0 (fun i ↦
      diffMatrix C i) a b
    have hBx : B.mulVec x = 0 := funext fun a ↦ by
      cases a using Fin.cases with
      | zero =>
        simp only [B, r0, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.cases_zero, sub_mul,
          ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, Pi.zero_apply]
        ring
      | succ i =>
        have hxi : (C.diff x) i = 0 := congrFun hx i
        rwa [diff_apply_eq_mulVec] at hxi
    have h_det_x : B.det • x = 0 := by
      have hmul : (B.adjugate * B).mulVec x = 0 := by
        rw [← Matrix.mulVec_mulVec, hBx, Matrix.mulVec_zero]
      rw [Matrix.adjugate_mul] at hmul
      ext m
      simpa [Matrix.mulVec, dotProduct, Matrix.one_apply] using congrFun hmul m
    have hB_lap := Matrix.det_succ_row_zero B
    rw [(mul_eq_zero.mp (congrFun h_det_x m₀)).resolve_right hm₀] at hB_lap
    have hterm : ∀ m : Fin (r + 1), (-1 : Λ) ^ (m : ℕ) * B 0 m * (B.submatrix Fin.succ
      m.succAbove).det = (if m = k then x j * cramerVector C m else 0) - (if m = j then x k *
      cramerVector C m else 0) := fun m ↦ by
      have hsub : B.submatrix Fin.succ m.succAbove = (diffMatrix C).submatrix id m.succAbove := by
        ext a b
        simp [B]
      change (-1 : Λ) ^ (m : ℕ) * r0 m * (B.submatrix Fin.succ m.succAbove).det = _
      rw [hsub]
      simp only [r0, cramerVector, maximalMinor]
      split_ifs
      all_goals ring
    rw [Finset.sum_congr rfl fun m _ ↦ hterm m, Finset.sum_sub_distrib] at hB_lap
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hB_lap
    linear_combination -hB_lap

private theorem bijective_dual_eval_self (Λ : Type u) [CommRing Λ] : Function.Bijective
    (Module.Dual.eval Λ Λ) := by
  refine ⟨fun a b hab ↦ ?_, fun G ↦ ⟨G LinearMap.id, LinearMap.ext fun f ↦ ?_⟩⟩
  · simpa only [Module.Dual.eval_apply, LinearMap.id_apply] using
      LinearMap.congr_fun hab LinearMap.id
  · have hf : f = LinearMap.mulRight Λ (f 1) := LinearMap.ext fun r ↦ by
      simpa only [LinearMap.mulRight_apply, smul_eq_mul, mul_one] using f.map_smul r (1 : Λ)
    have hsmul : LinearMap.mulRight Λ (f 1) = f 1 • LinearMap.mulRight Λ (1 : Λ) :=
      LinearMap.ext fun r ↦ by simp [LinearMap.mulRight_apply, mul_comm]
    have hid : LinearMap.mulRight Λ (1 : Λ) = LinearMap.id :=
      LinearMap.ext fun r ↦ mul_one r
    calc Module.Dual.eval Λ Λ (G LinearMap.id) f
        = f (G LinearMap.id * 1) := by rw [mul_one, Module.Dual.eval_apply]
      _ = G LinearMap.id * f 1 := f.map_smul (G LinearMap.id) 1
      _ = G (f 1 • LinearMap.mulRight Λ (1 : Λ)) := by
          rw [G.map_smul, hid, smul_eq_mul, mul_comm]
      _ = G f := by rw [← hsmul, ← hf]

private theorem bijective_dual_eval_of_equiv_self {Λ : Type u} [CommRing Λ] {N : Type v}
    [AddCommGroup N] [Module Λ N] (e : Λ ≃ₗ[Λ] N) : Function.Bijective (Module.Dual.eval Λ N) := by
  let ed : Module.Dual Λ (Module.Dual Λ N) ≃ₗ[Λ] Module.Dual Λ (Module.Dual Λ Λ) :=
    e.symm.dualMap.dualMap
  have h_eq : Module.Dual.eval Λ N = ed.symm.toLinearMap.comp ((Module.Dual.eval Λ Λ).comp
    e.symm.toLinearMap) := LinearMap.ext fun m ↦ LinearMap.ext fun f ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Module.Dual.eval_apply, ed,
        LinearEquiv.dualMap_symm, LinearEquiv.symm_symm, LinearEquiv.dualMap_apply,
        e.apply_symm_apply]
  rw [h_eq, LinearMap.coe_comp, LinearMap.coe_comp]
  exact ed.symm.bijective.comp ((bijective_dual_eval_self Λ).comp e.symm.bijective)

private theorem exists_linear_comb_of_mem_span_range {Λ : Type u} [CommRing Λ] {n : ℕ} (v : Fin n →
    Λ) {x : Λ} (hx : x ∈ Ideal.span (Set.range v)) : ∃ c : Fin n → Λ, ∑ k : Fin n, c k * v k = x :=
    by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, rfl⟩ := hy
    exact ⟨Pi.single k 1, by simp [Pi.single_apply, ite_mul]⟩
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨c₁, hc₁⟩ := h₁
    obtain ⟨c₂, hc₂⟩ := h₂
    exact ⟨c₁ + c₂, by simp [add_mul, Finset.sum_add_distrib, hc₁, hc₂]⟩
  | smul r _ _ h =>
    obtain ⟨c, hc⟩ := h
    refine ⟨r • c, ?_⟩
    rw [smul_eq_mul, ← hc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_assoc]

/-- Unit-ideal maximal-minor condition `cokerFittingIdeal C = ⊤` (coprime maximal minors). -/
def HasUnitMinorSpan {Λ : Type u} [CommRing Λ] {r : ℕ} (C : PerfectIwasawaComplex Λ (r + 1) r) :
    Prop := cokerFittingIdeal C = ⊤

/-- Under `HasUnitMinorSpan C` over an integral domain `Λ`, `cramerVector C` spans `H¹(C•)`. -/
theorem firstCohomology_eq_span_of_unitSpan {Λ : Type u} [CommRing Λ] [IsDomain Λ] {r : ℕ} (C :
    PerfectIwasawaComplex Λ (r + 1) r) (hunit : HasUnitMinorSpan C) : firstCohomology C =
    Submodule.span Λ {cramerVector C} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    (cramerVector_mem_firstCohomology C)))
  intro x hx
  have h1 : (1 : Λ) ∈ Ideal.span (Set.range (cramerVector C)) := by
    rw [← cokerFittingIdeal_eq_span_cramerVector, hunit]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := exists_linear_comb_of_mem_span_range (cramerVector C) h1
  rw [Submodule.mem_span_singleton]
  refine ⟨∑ k : Fin (r + 1), c k * x k, funext fun j ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  calc ∑ k : Fin (r + 1), c k * x k * cramerVector C j
      = ∑ k : Fin (r + 1), c k * (cramerVector C k * x j) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [mul_assoc, cramerVector_mul_eq_mul C hx k j]
    _ = (∑ k : Fin (r + 1), c k * cramerVector C k) * x j := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ (mul_assoc _ _ _).symm
    _ = x j := by rw [hc, one_mul]

/-- Bijectivity of scalar-span map `Λ →ₗ[Λ] firstCohomology C` on `cramerClass C`. -/
theorem unitSpan_bijective {Λ : Type u} [CommRing Λ] [IsDomain Λ] {r : ℕ}
    (C : PerfectIwasawaComplex Λ (r + 1) r) (hunit : HasUnitMinorSpan C) :
    Function.Bijective (LinearMap.toSpanSingleton Λ (firstCohomology C) (cramerClass C)) :=
  ⟨fun _ _ hab ↦ by
    have hz_ne : cramerVector C ≠ 0 := fun hz0 ↦ top_ne_bot (by
      rw [← hunit, cokerFittingIdeal_eq_span_cramerVector, hz0, Ideal.span_eq_bot]
      rintro _ ⟨_, rfl⟩
      rfl)
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hz_ne
    exact mul_right_cancel₀ hk₀ (congrFun (congrArg Subtype.val hab) k₀),
   fun ⟨x, hx⟩ ↦ by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp
      ((firstCohomology_eq_span_of_unitSpan C hunit).le hx)
    exact ⟨a, Subtype.ext rfl⟩⟩

/-- Linear equivalence `Λ ≃ₗ[Λ] firstCohomology C` (`a ↦ a • cramerClass C`) under
`HasUnitMinorSpan C`. -/
noncomputable def unitSpanFirstCohomologyEquiv {Λ : Type u} [CommRing Λ] [IsDomain Λ] {r : ℕ} (C :
    PerfectIwasawaComplex Λ (r + 1) r) (hunit : HasUnitMinorSpan C) : Λ ≃ₗ[Λ] firstCohomology C :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton Λ (firstCohomology C) (cramerClass C))
    (unitSpan_bijective C hunit)

/-- `unitSpanFirstCohomologyEquiv C hunit` maps `1` to `cramerClass C`. -/
@[scoped simp] theorem unitSpanFirstCohomologyEquiv_one {Λ : Type u} [CommRing Λ] [IsDomain Λ] {r :
    ℕ} (C : PerfectIwasawaComplex Λ (r + 1) r) (hunit : HasUnitMinorSpan C) :
    unitSpanFirstCohomologyEquiv C hunit 1 = cramerClass C := one_smul Λ (cramerClass C)

/-- Double-dual reflexivity of `firstCohomology C` under `HasUnitMinorSpan C`. -/
theorem bijective_dual_eval_of_unitSpan {Λ : Type u} [CommRing Λ] [IsDomain Λ] {r : ℕ} (C :
    PerfectIwasawaComplex Λ (r + 1) r) (hunit : HasUnitMinorSpan C) : Function.Bijective
    (Module.Dual.eval Λ (firstCohomology C)) :=
  bijective_dual_eval_of_equiv_self (unitSpanFirstCohomologyEquiv C hunit)

/-- Divided Cramer factorization `cramerVector C = g • u` with `g ≠ 0` and primitive `u`. -/
def IsDividedCramerFactorization {Λ : Type u} [CommRing Λ] {r : ℕ} (C : PerfectIwasawaComplex Λ (r +
    1) r) (g : Λ) (u : Fin (r + 1) → Λ) : Prop :=
  g ≠ 0 ∧ cramerVector C = g • u ∧ ∀ d : Λ, (∀ j : Fin (r + 1), d ∣ u j) → IsUnit d

/-- The common minor factor `g` of any `IsDividedCramerFactorization C g u` is nonzero. -/
theorem ne_zero_of_dividedCramer {Λ : Type u} [CommRing Λ] {r : ℕ}
    (C : PerfectIwasawaComplex Λ (r + 1) r) {g : Λ} {u : Fin (r + 1) → Λ}
    (hf : IsDividedCramerFactorization C g u) : g ≠ 0 :=
  hf.1

/-- Any primitive divided Cramer vector `u` lies in `firstCohomology C` and is nonzero. -/
theorem mem_and_ne_zero_of_dividedCramer {Λ : Type u} [CommRing Λ] [IsDomain Λ] {r : ℕ} (C :
    PerfectIwasawaComplex Λ (r + 1) r) {g : Λ} {u : Fin (r + 1) → Λ} (hf :
    IsDividedCramerFactorization C g u) : u ∈ firstCohomology C ∧ u ≠ 0 := by
  rcases hf with ⟨hg, hgu, hprim⟩
  refine ⟨?_, fun hu0 ↦ not_isUnit_zero (hprim 0 fun j ↦ by simp [hu0])⟩
  have h0 : g • C.diff u = 0 := by rw [← map_smul, ← hgu, diff_cramerVector_eq_zero]
  exact funext fun i ↦ (mul_eq_zero.mp (congrFun h0 i)).resolve_left hg

private noncomputable def finTupleGcd {Λ : Type u} [CommRing Λ] [IsDomain Λ]
    (G : GCDMonoid Λ) : ∀ {n : ℕ}, (Fin n → Λ) → Λ
  | 0, _ => 0
  | _ + 1, v => @GCDMonoid.gcd Λ _ G (v 0) (finTupleGcd G (v ∘ Fin.succ))

private theorem finTupleGcd_dvd {Λ : Type u} [CommRing Λ] [IsDomain Λ] (G : GCDMonoid Λ) {n : ℕ}
    (v : Fin n → Λ) (j : Fin n) : finTupleGcd G v ∣ v j := by
  induction n with
  | zero => nomatch j
  | succ _ ih =>
    cases j using Fin.cases with
    | zero => exact @GCDMonoid.gcd_dvd_left Λ _ G _ _
    | succ k => exact (@GCDMonoid.gcd_dvd_right Λ _ G _ _).trans (ih (v ∘ Fin.succ) k)

private theorem dvd_finTupleGcd {Λ : Type u} [CommRing Λ] [IsDomain Λ] (G : GCDMonoid Λ) {n : ℕ}
    (v : Fin n → Λ) {d : Λ} (hd : ∀ j : Fin n, d ∣ v j) : d ∣ finTupleGcd G v := by
  induction n with
  | zero => exact dvd_zero _
  | succ _ ih =>
    exact @GCDMonoid.dvd_gcd Λ _ G _ _ _ (hd 0) (ih (v ∘ Fin.succ) fun k ↦ hd k.succ)

private theorem isUnit_of_mul_eq_one_comm {R : Type u} [CommRing R] (a b : R) (h : a * b = 1) :
    IsUnit a := ⟨⟨a, b, h, by rw [mul_comm, h]⟩, rfl⟩

private theorem span_eq_of_gcdMonoid {Λ : Type u} [CommRing Λ] [IsDomain Λ] [GCDMonoid Λ] {r : ℕ} (C
    : PerfectIwasawaComplex Λ (r + 1) r) {g : Λ} {u : Fin (r + 1) → Λ} (hf :
    IsDividedCramerFactorization C g u) : firstCohomology C = Submodule.span Λ {u} := by
  obtain ⟨hu_mem, hu_ne⟩ := mem_and_ne_zero_of_dividedCramer C hf
  rcases hf with ⟨hg, hgu, hprim⟩
  refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_mem))
  intro x hx
  rw [Submodule.mem_span_singleton]
  obtain ⟨k₀, huk₀⟩ := Function.ne_iff.mp hu_ne
  have hcross : ∀ k j : Fin (r + 1), u k * x j = x k * u j := fun k j ↦ by
    have hc := cramerVector_mul_eq_mul C hx k j
    rw [hgu] at hc
    simp only [Pi.smul_apply, smul_eq_mul] at hc
    exact mul_left_cancel₀ hg (by linear_combination hc)
  by_cases hxk₀ : x k₀ = 0
  · refine ⟨0, funext fun j ↦ ?_⟩
    have hj := hcross k₀ j
    rw [hxk₀, zero_mul] at hj
    simp [(mul_eq_zero.mp hj).resolve_left huk₀]
  · have hd_ne : gcd (u k₀) (x k₀) ≠ 0 := gcd_ne_zero_of_left huk₀
    obtain ⟨u', hu'⟩ := gcd_dvd_left (u k₀) (x k₀)
    obtain ⟨x', hx'⟩ := gcd_dvd_right (u k₀) (x k₀)
    have hu'_ne : u' ≠ 0 := fun h0 ↦ by
      rw [hu', h0, mul_zero] at huk₀
      exact huk₀ rfl
    have h_assoc := gcd_mul_left' (gcd (u k₀) (x k₀)) u' x'
    rw [← hu', ← hx'] at h_assoc
    obtain ⟨v0, hv0⟩ := h_assoc
    have h_gcd_eq : (v0 : Λ) = gcd u' x' := mul_left_cancel₀ hd_ne hv0
    have h_rel : ∀ j : Fin (r + 1), u' * x j = x' * u j := fun j ↦ by
      have hc' : (gcd (u k₀) (x k₀) * u') * x j = (gcd (u k₀) (x k₀) * x') * u j := by
        rw [← hu', ← hx']
        exact hcross k₀ j
      rw [mul_assoc, mul_assoc] at hc'
      exact mul_left_cancel₀ hd_ne hc'
    have hu'_dvd : ∀ j : Fin (r + 1), u' ∣ u j := fun j ↦ by
      obtain ⟨q, hq⟩ := dvd_gcd_mul_of_dvd_mul (m := x') (n := u j) (k := u') ⟨x j, (h_rel j).symm⟩
      rw [← h_gcd_eq] at hq
      refine ⟨q * (↑v0⁻¹ : Λ), ?_⟩
      calc u j = ((v0 : Λ) * (↑v0⁻¹ : Λ)) * u j := by rw [Units.mul_inv, one_mul]
        _ = ((v0 : Λ) * u j) * (↑v0⁻¹ : Λ) := by ring
        _ = u' * (q * (↑v0⁻¹ : Λ)) := by rw [hq, mul_assoc]
    obtain ⟨vu, hvu⟩ := hprim u' hu'_dvd
    refine ⟨x' * (↑vu⁻¹ : Λ), funext fun j ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    have hvu_inv : u' * (↑vu⁻¹ : Λ) = 1 := by
      rw [← hvu]
      exact Units.mul_inv vu
    exact mul_left_cancel₀ hu'_ne (by linear_combination hvu_inv * (x' * u j) - h_rel j)

/-- Existence of a primitive divided Cramer factorization over any UFD `Λ` when `H²` is torsion. -/
theorem exists_dividedCramerFactorization {Λ : Type u} [CommRing Λ] [IsDomain Λ]
    [UniqueFactorizationMonoid Λ] {r : ℕ} (C : PerfectIwasawaComplex Λ (r + 1) r) (htors :
    Module.IsTorsion Λ ((Fin r → Λ) ⧸ secondCohomologyRel C)) : ∃ (g : Λ) (u : Fin (r + 1) → Λ),
    IsDividedCramerFactorization C g u := by
  have hfit : cokerFittingIdeal C ≠ ⊥ := (isTorsion_coker_iff_fittingIdeal_ne_bot C).mp htors
  have hz_ne : cramerVector C ≠ 0 := fun hz0 ↦ hfit (by
    rw [cokerFittingIdeal_eq_span_cramerVector, hz0, Ideal.span_eq_bot]
    rintro _ ⟨_, rfl⟩
    rfl)
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hz_ne
  let G : GCDMonoid Λ := UniqueFactorizationMonoid.toGCDMonoid Λ
  let g : Λ := finTupleGcd G (cramerVector C)
  have hg_dvd : ∀ j : Fin (r + 1), g ∣ cramerVector C j := finTupleGcd_dvd G (cramerVector C)
  have hg_ne : g ≠ 0 := fun hg0 ↦ hj₀ (zero_dvd_iff.mp (hg0 ▸ hg_dvd j₀))
  choose u hu using hg_dvd
  refine ⟨g, u, hg_ne, funext hu, fun d hd ↦ ?_⟩
  have hgd : ∀ j : Fin (r + 1), g * d ∣ cramerVector C j := fun j ↦ by
    obtain ⟨q, hq⟩ := hd j
    exact ⟨q, by rw [hu j, hq, mul_assoc]⟩
  obtain ⟨w, hw⟩ := dvd_finTupleGcd G (cramerVector C) hgd
  exact isUnit_of_mul_eq_one_comm d w (mul_left_cancel₀ hg_ne (by linear_combination hw.symm))

/-- Over a UFD `Λ`, any divided Cramer generator `u` spans `firstCohomology C` freely. -/
theorem firstCohomology_eq_span_of_dividedCramer {Λ : Type u} [CommRing Λ] [IsDomain Λ]
    [UniqueFactorizationMonoid Λ] {r : ℕ} (C : PerfectIwasawaComplex Λ (r + 1) r) {g : Λ} {u : Fin
    (r + 1) → Λ} (hf : IsDividedCramerFactorization C g u) : firstCohomology C = Submodule.span Λ
    {u} :=
  @span_eq_of_gcdMonoid Λ _ _ (UniqueFactorizationMonoid.toGCDMonoid Λ) r C g u hf

/-- Bijectivity of scalar-span map `Λ →ₗ[Λ] firstCohomology C` on a divided Cramer generator. -/
theorem dividedCramer_bijective {Λ : Type u} [CommRing Λ] [IsDomain Λ]
    [UniqueFactorizationMonoid Λ] {r : ℕ} (C : PerfectIwasawaComplex Λ (r + 1) r) {g : Λ}
    {u : Fin (r + 1) → Λ} (hf : IsDividedCramerFactorization C g u) :
    Function.Bijective (LinearMap.toSpanSingleton Λ (firstCohomology C)
      ⟨u, (mem_and_ne_zero_of_dividedCramer C hf).1⟩) :=
  ⟨fun _ _ hab ↦ by
    obtain ⟨k₀, huk₀⟩ := Function.ne_iff.mp (mem_and_ne_zero_of_dividedCramer C hf).2
    exact mul_right_cancel₀ huk₀ (congrFun (congrArg Subtype.val hab) k₀),
   fun ⟨x, hx⟩ ↦ by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp
      ((firstCohomology_eq_span_of_dividedCramer C hf).le hx)
    exact ⟨a, rfl⟩⟩

/-- Linear isomorphism `Λ ≃ₗ[Λ] firstCohomology C` induced by a divided Cramer generator `u`. -/
noncomputable def dividedCramerEquiv {Λ : Type u} [CommRing Λ] [IsDomain Λ]
    [UniqueFactorizationMonoid Λ] {r : ℕ} (C : PerfectIwasawaComplex Λ (r + 1) r) {g : Λ} {u : Fin
    (r + 1) → Λ} (hf : IsDividedCramerFactorization C g u) : Λ ≃ₗ[Λ] firstCohomology C :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton Λ (firstCohomology C)
    ⟨u, (mem_and_ne_zero_of_dividedCramer C hf).1⟩) (dividedCramer_bijective C hf)

/-- `dividedCramerEquiv C hf` sends `1 : Λ` to the divided Cramer vector `u`. -/
@[scoped simp] theorem dividedCramerEquiv_apply_one {Λ : Type u} [CommRing Λ] [IsDomain Λ]
    [UniqueFactorizationMonoid Λ] {r : ℕ} (C : PerfectIwasawaComplex Λ (r + 1) r) {g : Λ} {u : Fin
    (r + 1) → Λ} (hf : IsDividedCramerFactorization C g u) : (dividedCramerEquiv C hf 1 : Fin (r +
    1) → Λ) = u := one_smul Λ u

/-- Kato-Nekovář rank-one freeness and `Λ`-reflexivity of `firstCohomology C` over any UFD `Λ`. -/
theorem free_and_reflexive_of_isTorsion_ufd {Λ : Type u} [CommRing Λ] [IsDomain Λ]
    [UniqueFactorizationMonoid Λ] {r : ℕ} (C : PerfectIwasawaComplex Λ (r + 1) r) (htors :
    Module.IsTorsion Λ ((Fin r → Λ) ⧸ secondCohomologyRel C)) : Nonempty (Λ ≃ₗ[Λ] firstCohomology C)
    ∧ Function.Bijective (Module.Dual.eval Λ (firstCohomology C)) ∧ Module.IsReflexive Λ
    (firstCohomology C) := by
  obtain ⟨g, u, hf⟩ := exists_dividedCramerFactorization C htors
  let e := dividedCramerEquiv C hf
  have hbij := bijective_dual_eval_of_equiv_self e
  exact ⟨⟨e⟩, hbij, ⟨hbij⟩⟩

/-- Factorization `cokerFittingIdeal C = Ideal.span {g} * Ideal.span (Set.range u)`. -/
theorem fittingIdeal_eq_mul_of_dividedCramer {Λ : Type u} [CommRing Λ] {r : ℕ} (C :
    PerfectIwasawaComplex Λ (r + 1) r) {g : Λ} {u : Fin (r + 1) → Λ} (hf :
    IsDividedCramerFactorization C g u) : cokerFittingIdeal C = Ideal.span {g} * Ideal.span
    (Set.range u) := by
  rw [cokerFittingIdeal_eq_span_cramerVector, hf.2.1, Ideal.span_mul_span]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro x ⟨j, rfl⟩
    exact Ideal.subset_span ⟨g, Set.mem_singleton g, u j, ⟨j, rfl⟩, rfl⟩
  · rintro x ⟨a, ha, b, ⟨j, rfl⟩, rfl⟩
    rw [Set.mem_singleton_iff.mp ha]
    exact Ideal.subset_span ⟨j, rfl⟩

/-- Zero codimension-one Fitting defect when `Ideal.span (Set.range u) = ⊤`. -/
theorem fittingIdeal_eq_span_gcd_of_unitDefect {Λ : Type u} [CommRing Λ] {r : ℕ} (C :
    PerfectIwasawaComplex Λ (r + 1) r) {g : Λ} {u : Fin (r + 1) → Λ} (hf :
    IsDividedCramerFactorization C g u) (h_top : Ideal.span (Set.range u) = ⊤) : cokerFittingIdeal C
    = Ideal.span {g} ∧ g ∈ Module.annihilator Λ ((Fin r → Λ) ⧸ secondCohomologyRel C) := by
  have hfit : cokerFittingIdeal C = Ideal.span {g} := by
    rw [fittingIdeal_eq_mul_of_dividedCramer C hf, h_top, Ideal.mul_top]
  exact ⟨hfit, cokerFittingIdeal_le_annihilator C (hfit ▸ Ideal.mem_span_singleton_self g)⟩

/-- Codimension-two pseudo-null annihilator divisibility: `(g) * span(u) ≤ ann_Λ(H²(C•))`. -/
theorem annihilator_divisibility_of_dividedCramer {Λ : Type u} [CommRing Λ] {r : ℕ} (C :
    PerfectIwasawaComplex Λ (r + 1) r) {g : Λ} {u : Fin (r + 1) → Λ} (hf :
    IsDividedCramerFactorization C g u) : Ideal.span {g} * Ideal.span (Set.range u) ≤
    Module.annihilator Λ ((Fin r → Λ) ⧸ secondCohomologyRel C) := by
  rw [← fittingIdeal_eq_mul_of_dividedCramer C hf]
  exact cokerFittingIdeal_le_annihilator C
end CramerAndReflexivity
end PaperLib.NumberTheory.EulerSystems.KatoPerfectIwasw
