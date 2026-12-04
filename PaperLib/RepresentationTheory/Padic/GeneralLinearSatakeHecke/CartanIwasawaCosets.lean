/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Reductive.CartanDecomposition
public import Mathlib.Basic.Complex.Basic
public import Mathlib.NumberTheory.Padics.LocalField
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
public import TauCeti.NumberTheory.LocalField.Padic

import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import TauCeti.LinearAlgebra.Matrix.Divisibility
import TauCeti.LinearAlgebra.Matrix.InvariantFactor

/-!
# Cartan Double Cosets, Split Iwasawa Decomposition, and Borel Modular Character for `GL_n(F)`

Over a nonarchimedean local field `F` with ring of integers `𝒪[F]`, uniformizer `π`, and
residue field cardinality `q = Nat.card 𝓀[F]`, this module develops the foundational double-coset,
split Iwasawa, transvection, and Borel modular-character infrastructure extending
`CartanDecomposition` and `TauCeti.transvectionUnit`:

* **Cartan partition, minor bounds, and integral matrices**: `cartanDoubleCosetSet`,
  `pairwiseDisjoint_cartanDoubleCosetSet`, `iUnion_cartanDoubleCosetSet_eq_univ`,
  `addVal_minor_bound_of_mem_cartanDoubleCoset`, and `mem_integralMatrixSubring_doubleCoset_iff`
  characterizing `M_n(𝒪[F]) ∩ GL_n(F)` via `0 ≤ λ_i` and `v(det g) = ∑ i, λ_i`.
* **Iwasawa decomposition `B(F) = T(F) ⋉ N(F)` and uniqueness**:
  `existsUnique_diag_mul_upperUnitriangular`, `exists_iwasawa_diag_mul_upperUnitriangular`,
  `iwasawa_coweight_unique`, `integralUpperTriangularSubgroup`, and
  `integralUpperUnitriangularSubgroup`.
* **Weyl vector `2ρ`, Borel modular character `δ_B`, and `δ_B^{1/2}` compatibility**: `twoRho`,
  `twoRhoPairing`, `modularHalfChar`, `borelModularCharWeight`, `borelModularChar`,
  `borelModularChar_diagonalHom_cartanDiag`, `borelModularChar_eq_prod_normalizedAbsoluteValue`,
  and `modularHalfChar_sq_eq_borelModularCharWeight`.
* **Elementary upper-unitriangular transvections**: `upperTransvectionUnit` wrapping
  `TauCeti.transvectionUnit` inside `TauCeti.upperUnitriangularGroup (Fin n) F`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* I. Satake, *Theory of spherical functions on reductive algebraic groups over $p$-adic fields*,
  Publ. Math. IHÉS 18 (1963), 5–69.
* B. Gross, *On the Satake isomorphism*, Galois Representations in Arithmetic Algebraic Geometry,
  LMS Lecture Notes 254 (1998), 223–237.
-/

public section

open Matrix ValuativeRel IsNonarchimedeanLocalField
open Matrix.GeneralLinearGroup
open scoped Pointwise HeckeCosetModule

namespace PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke

/-! ### 1. Cartan Double-Coset Partition, Minor Bounds, and Integral Matrices -/

section CartanPartitionAlgebraic

variable {F : Type*} [Field F] [ValuativeRel F]

/-- The Cartan double-coset subset `K₀ π^λ K₀ ⊆ GL_n(F)` for a uniformizer `π` and dominant
coweight `λ`. -/
noncomputable def cartanDoubleCosetSet {n : ℕ} (π : Fˣ)
    (lam : HeckeCosetModule.DominantCoweight n) : Set (GL (Fin n) F) :=
  DoubleCoset.doubleCoset (cartanDiag π lam.val : GL (Fin n) F)
    (integralSubgroup (Fin n) 𝒪[F]) (integralSubgroup (Fin n) 𝒪[F])

/-- Definitional unfolding of `cartanDoubleCosetSet`. -/
theorem cartanDoubleCosetSet_def {n : ℕ} (π : Fˣ) (lam : HeckeCosetModule.DominantCoweight n) :
    cartanDoubleCosetSet π lam =
      DoubleCoset.doubleCoset (cartanDiag π lam.val : GL (Fin n) F)
        (integralSubgroup (Fin n) 𝒪[F]) (integralSubgroup (Fin n) 𝒪[F]) := by
  dsimp only [cartanDoubleCosetSet]

/-- Membership characterization for `cartanDoubleCosetSet`. -/
@[grind =]
theorem mem_cartanDoubleCosetSet_iff {n : ℕ} (π : Fˣ)
    (lam : HeckeCosetModule.DominantCoweight n) (g : GL (Fin n) F) :
    g ∈ cartanDoubleCosetSet π lam ↔
      ∃ k₁ ∈ integralSubgroup (Fin n) 𝒪[F], ∃ k₂ ∈ integralSubgroup (Fin n) 𝒪[F],
        g = k₁ * (cartanDiag π lam.val : GL (Fin n) F) * k₂ :=
  DoubleCoset.mem_doubleCoset

/-- The diagonal matrix `cartanDiag π lam.val` belongs to `cartanDoubleCosetSet π lam`. -/
theorem cartanDiag_mem_cartanDoubleCosetSet {n : ℕ} (π : Fˣ)
    (lam : HeckeCosetModule.DominantCoweight n) :
    (cartanDiag π lam.val : GL (Fin n) F) ∈ cartanDoubleCosetSet π lam :=
  DoubleCoset.mem_doubleCoset_self _ _ _

/-- Every permutation matrix belongs to `integralSubgroup (Fin n) 𝒪[F]`. -/
theorem permutationGL_mem_integralSubgroup {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (TauCeti.permutationGL (k := F) w : GL (Fin n) F) ∈ integralSubgroup (Fin n) 𝒪[F] := by
  have hperm (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
      ((TauCeti.permutationGL (k := F) σ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j ∈
        𝒪[F] := by
    rw [TauCeti.permutationGL_coe]
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
      Option.some.injEq]
    split_ifs <;> [exact one_mem _; exact zero_mem _]
  refine ⟨hperm w, fun i j ↦ ?_⟩
  rw [show ((TauCeti.permutationGL (k := F) w)⁻¹ : GL (Fin n) F) =
      TauCeti.permutationGL (k := F) w⁻¹ from
    (MonoidHom.map_inv (TauCeti.permutationGL (k := F)) w).symm]
  exact hperm w⁻¹ i j

omit [ValuativeRel F] in
/-- Embedding of `diagonalHom` at `π^ν` agrees with `cartanDiag π ν`. -/
theorem coe_diagonalHom_coweight {n : ℕ} (π : Fˣ) (ν : Multiplicative (Fin n → ℤ)) :
    (TauCeti.UpperTriangularGroup.diagonalHom (R := F)
      (fun i ↦ π ^ (Multiplicative.toAdd ν i)) : GL (Fin n) F) = cartanDiag π ν := by
  ext i j
  rw [TauCeti.UpperTriangularGroup.coe_diagonalHom, coe_cartanDiag, TauCeti.diagGL_coe,
    Matrix.diagonal_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

end CartanPartitionAlgebraic

section CartanPartition

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- **Disjointness of Cartan double cosets**: distinct dominant coweights yield disjoint double
cosets `K₀ π^λ K₀`. -/
theorem pairwiseDisjoint_cartanDoubleCosetSet {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) :
    Set.PairwiseDisjoint (Set.univ : Set (HeckeCosetModule.DominantCoweight n))
      (cartanDoubleCosetSet π) := by
  intro μ _ lam _ hne
  by_contra hnot
  exact absurd ((cartan_eq_iff hπ).mp (DoubleCoset.eq_of_not_disjoint hnot)) hne

/-- **Cartan exhaustion of `GL_n(F)`**: `GL_n(F)` is covered by the dominant Cartan double
cosets `K₀ π^λ K₀`. -/
theorem iUnion_cartanDoubleCosetSet_eq_univ {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) :
    (⋃ lam : HeckeCosetModule.DominantCoweight n, cartanDoubleCosetSet π lam) = Set.univ := by
  ext g; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact exists_cartan_decomp hπ g

/-- Every element of `K₀ = GL_n(𝒪[F])` has determinant of normalized valuation `1`. -/
theorem normalizedValuation_det_integral_eq_one {n : ℕ} {k : GL (Fin n) F}
    (hk : k ∈ integralSubgroup (Fin n) 𝒪[F]) :
    TauCeti.normalizedValuation F (det k) = 1 := by
  let k0 : GL (Fin n) 𝒪[F] := (equivIntegralSubgroup (Fin n) 𝒪[F]).symm ⟨k, hk⟩
  have hdet_eq : (det k : Fˣ) = Units.map (algebraMap 𝒪[F] F).toMonoidHom (det k0) := by
    apply Units.ext
    have hk0 : (k : Matrix (Fin n) (Fin n) F) =
        (k0 : Matrix (Fin n) (Fin n) 𝒪[F]).map (algebraMap 𝒪[F] F) := by
      ext i j
      exact (equivIntegralSubgroup_symm_apply_val (n := Fin n) (O := 𝒪[F]) ⟨k, hk⟩ i j).symm
    change (k : Matrix (Fin n) (Fin n) F).det = ((det k0 : 𝒪[F]) : F)
    rw [hk0, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
  rw [hdet_eq, TauCeti.normalizedValuation_eq_one_iff]
  exact (Valuation.Integers.isUnit_iff_valuation_eq_one
    (Valuation.integer.integers (valuation F))).mp (det k0).isUnit

/-- Normalized valuation of the determinant of `cartanDiag π lam`. -/
theorem normalizedValuation_det_cartanDiag {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (lam : Multiplicative (Fin n → ℤ)) :
    TauCeti.normalizedValuation F (det (cartanDiag π lam : GL (Fin n) F)) =
      Multiplicative.ofAdd (∑ i : Fin n, Multiplicative.toAdd lam i) := by
  have hdet_u : det (cartanDiag π lam : GL (Fin n) F) =
      ∏ i : Fin n, π ^ (Multiplicative.toAdd lam i) := Units.ext (by
    simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val]
    change (cartanDiag π lam : Matrix (Fin n) (Fin n) F).det = _
    rw [coe_cartanDiag, Matrix.det_diagonal])
  rw [hdet_u, map_prod]; apply Multiplicative.toAdd.injective; rw [toAdd_prod, toAdd_ofAdd]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_zpow, toAdd_zpow, (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd, smul_eq_mul,
      _root_.mul_one]

private lemma exists_unit_mul_zpow_ne_zero {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (x : Fˣ) :
    ∃ u : 𝒪[F]ˣ, (x : F) = (u : F) *
      (π : F) ^ (Multiplicative.toAdd (TauCeti.normalizedValuation F x)) := by
  let k := Multiplicative.toAdd (TauCeti.normalizedValuation F x)
  let uF : Fˣ := x * (π ^ k)⁻¹
  have huF_val : TauCeti.normalizedValuation F uF = 1 := Multiplicative.toAdd.injective (by
    dsimp [uF]; rw [map_mul, map_inv, map_zpow, toAdd_mul, toAdd_inv, toAdd_zpow,
      (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd, smul_eq_mul, _root_.mul_one]
    exact add_neg_cancel _)
  have huF_int : (uF : F) ∈ 𝒪[F] ∧ (↑uF⁻¹ : F) ∈ 𝒪[F] := by
    rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
      TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg, map_inv, toAdd_inv, huF_val,
      toAdd_one, neg_zero]
    exact ⟨le_rfl, le_rfl⟩
  let u : 𝒪[F]ˣ := ⟨⟨(uF : F), huF_int.1⟩, ⟨(↑uF⁻¹ : F), huF_int.2⟩,
    Subtype.ext (Units.mul_inv uF), Subtype.ext (Units.inv_mul uF)⟩
  have hback : (x : F) = (uF : F) * ((π ^ k : Fˣ) : F) := by
    rw [← Units.val_mul]; exact congrArg Units.val (by simp [uF])
  exact ⟨u, by simpa [u, Units.val_zpow_eq_zpow_val] using hback⟩

/-- Valuation of an integral element `u ∈ 𝒪[F]` matching `x : Fˣ` in `F` under `addVal 𝒪[F]`. -/
theorem addVal_eq_toNat_normalizedValuation {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) {ϖ : 𝒪[F]} (hϖ_irr : Irreducible ϖ)
    (hϖ_eq : (ϖ : F) = (π : F)) (u : 𝒪[F]) (x : Fˣ) (hx : (u : F) = (x : F)) :
    _root_.IsDiscreteValuationRing.addVal 𝒪[F] u =
      ((Multiplicative.toAdd (TauCeti.normalizedValuation F x)).toNat : ℕ∞) := by
  obtain ⟨u₀, hu₀⟩ := exists_unit_mul_zpow_ne_zero hπ x
  have hnn : 0 ≤ Multiplicative.toAdd (TauCeti.normalizedValuation F x) := by
    rw [← TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg, ← hx]; exact u.2
  have hu_eq : u =
      (u₀ : 𝒪[F]) * ϖ ^ (Multiplicative.toAdd (TauCeti.normalizedValuation F x)).toNat :=
    Subtype.ext (by
      change (u : F) = ((u₀ : 𝒪[F]) : F) * (ϖ : F) ^ _
      rw [hx, hu₀, hϖ_eq, ← zpow_natCast, Int.toNat_of_nonneg hnn])
  rw [hu_eq, (_root_.IsDiscreteValuationRing.addVal 𝒪[F]).map_mul,
    AddValuation.map_eq_zero_of_isUnit (fun _ ↦ bot_le) u₀.isUnit, zero_add,
    _root_.IsDiscreteValuationRing.addVal_pow,
    _root_.IsDiscreteValuationRing.addVal_uniformizer hϖ_irr, nsmul_eq_mul, _root_.mul_one]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma integral_mat_of_mem_K {n : ℕ} {k : GL (Fin n) F}
    (hk : k ∈ integralSubgroup (Fin n) 𝒪[F]) :
    ∃ K0 : Matrix (Fin n) (Fin n) 𝒪[F],
      IsUnit K0.det ∧ K0.map (algebraMap 𝒪[F] F) = (k : Matrix (Fin n) (Fin n) F) := by
  let k0 : GL (Fin n) 𝒪[F] := (equivIntegralSubgroup (Fin n) 𝒪[F]).symm ⟨k, hk⟩
  refine ⟨k0, (Matrix.isUnit_iff_isUnit_det _).mp k0.isUnit, ?_⟩
  ext i j; exact equivIntegralSubgroup_symm_apply_val (n := Fin n) (O := 𝒪[F]) ⟨k, hk⟩ i j

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma revPerm_conj_diag {n : ℕ} {R : Type*} [CommRing R] (d : Fin n → R) :
    ((TauCeti.permutationGL (k := R) Fin.revPerm : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) *
      Matrix.diagonal (fun i ↦ d (Fin.rev i)) *
      (((TauCeti.permutationGL (k := R) Fin.revPerm)⁻¹ : GL (Fin n) R) :
        Matrix (Fin n) (Fin n) R) = Matrix.diagonal d := by
  have hW : ((TauCeti.permutationGL (k := R) Fin.revPerm : GL (Fin n) R) :
      Matrix (Fin n) (Fin n) R) = Fin.revPerm.permMatrix R := by
    rw [TauCeti.permutationGL_coe]; rfl
  have hWi : (((TauCeti.permutationGL (k := R) Fin.revPerm)⁻¹ : GL (Fin n) R) :
      Matrix (Fin n) (Fin n) R) = Fin.revPerm.permMatrix R := by
    rw [show (TauCeti.permutationGL (k := R) Fin.revPerm)⁻¹ =
      TauCeti.permutationGL (k := R) Fin.revPerm⁻¹ from
      (MonoidHom.map_inv (TauCeti.permutationGL (k := R)) Fin.revPerm).symm,
      TauCeti.permutationGL_coe, inv_inv]
  rw [hW, hWi]; ext i j
  simp only [Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, Matrix.diagonal_apply]
  have h1 (x : Fin n) : (∑ k : Fin n, (if Fin.revPerm i = k then (1 : R) else 0) *
      (if k = x then d (Fin.rev k) else 0)) =
      if x = Fin.rev i then d (Fin.rev (Fin.rev i)) else 0 := by
    rw [Finset.sum_eq_single (Fin.rev i) (fun k _ hk ↦ by simp [Fin.revPerm, eq_comm, hk])
      (by simp)]
    by_cases hx : x = Fin.rev i <;> simp [Fin.revPerm, hx, eq_comm]
  simp_rw [h1]
  rw [Finset.sum_eq_single (Fin.rev i) (fun x _ hx ↦ by simp [hx]) (by simp)]
  by_cases hij : i = j
  · subst hij; simp [Fin.rev_rev, show Fin.revPerm (Fin.rev i) = i from Fin.rev_rev i]
  · simp [hij]

/-- **Minor-valuation invariants of a Cartan double coset**: for `g ∈ K₀ π^λ K₀` and any integer
shift `m : ℕ` making `λ_i + m ≥ 0`, the integral matrix `M = π^m g ∈ M_n(𝒪[F])` has minimum
`k × k`-minor valuation `∑_{i < k} (λ_{n - 1 - i} + m)`. -/
theorem addVal_minor_bound_of_mem_cartanDoubleCoset {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) {lam : HeckeCosetModule.DominantCoweight n}
    {g : GL (Fin n) F} (hg : g ∈ cartanDoubleCosetSet π lam) {m : ℕ}
    (hm : ∀ i : Fin n, 0 ≤ Multiplicative.toAdd lam.val i + (m : ℤ)) :
    ∃ M : Matrix (Fin n) (Fin n) 𝒪[F],
      M.map (algebraMap 𝒪[F] F) = ((π : F) ^ m) • (g : Matrix (Fin n) (Fin n) F) ∧
      ∀ (k : ℕ) (hk : k ≤ n),
        (∃ f₁ g₁ : Fin k → Fin n,
          _root_.IsDiscreteValuationRing.addVal 𝒪[F] (M.submatrix f₁ g₁).det =
            (∑ i : Fin k, ((Multiplicative.toAdd lam.val
              (Fin.rev (Fin.castLE hk i)) + m).toNat : ℕ) : ℕ∞)) ∧
        ∀ f₁ g₁ : Fin k → Fin n,
          (∑ i : Fin k, ((Multiplicative.toAdd lam.val
            (Fin.rev (Fin.castLE hk i)) + m).toNat : ℕ) : ℕ∞) ≤
              _root_.IsDiscreteValuationRing.addVal 𝒪[F] (M.submatrix f₁ g₁).det := by
  obtain ⟨ϖ, hϖ_irr, hϖ_eq⟩ := (TauCeti.isUniformizer_iff_exists_irreducible (K := F) π).mp hπ
  obtain ⟨k₁, hk₁, k₂, hk₂, hdiag⟩ := (mem_cartanDoubleCosetSet_iff π lam g).mp hg
  obtain ⟨K₁, hK₁, hK₁m⟩ := integral_mat_of_mem_K hk₁
  obtain ⟨K₂, hK₂, hK₂m⟩ := integral_mat_of_mem_K hk₂
  have hd_int (i : Fin n) : (π : F) ^ (Multiplicative.toAdd lam.val i + (m : ℤ)) ∈ 𝒪[F] := by
    rw [← show (π : F) ^ (((Multiplicative.toAdd lam.val i + (m : ℤ)).toNat : ℕ) : ℤ) = _ from
      congrArg ((π : F) ^ ·) (Int.toNat_of_nonneg (hm i)), zpow_natCast]
    exact (𝒪[F]).pow_mem (hϖ_eq ▸ ϖ.2) _
  let d : Fin n → 𝒪[F] := fun i ↦ ⟨_, hd_int i⟩
  have hd_mat : (Matrix.diagonal d).map (algebraMap 𝒪[F] F) =
      ((π : F) ^ m) • (cartanDiag π lam.val : Matrix (Fin n) (Fin n) F) := by
    ext i j; simp only [Matrix.map_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul,
      coe_cartanDiag]
    split_ifs with hij
    · subst hij
      change (π : F) ^ (Multiplicative.toAdd lam.val i + (m : ℤ)) =
        (π : F) ^ m * (π : F) ^ (Multiplicative.toAdd lam.val i)
      rw [← zpow_natCast, ← zpow_add₀ π.ne_zero]; congr 1; omega
    · simp
  let Wgl : GL (Fin n) 𝒪[F] := TauCeti.permutationGL (k := 𝒪[F]) Fin.revPerm
  let d_rev : Fin n → 𝒪[F] := fun i ↦ d (Fin.rev i)
  let M : Matrix (Fin n) (Fin n) 𝒪[F] := K₁ * Matrix.diagonal d * K₂
  have hM_O : M = K₁ * (Wgl : Matrix (Fin n) (Fin n) 𝒪[F]) * Matrix.diagonal d_rev *
      (↑Wgl⁻¹ : Matrix (Fin n) (Fin n) 𝒪[F]) * K₂ := by
    have hconj := revPerm_conj_diag (R := 𝒪[F]) d
    change K₁ * Matrix.diagonal d * K₂ = _
    rw [← hconj]; simp only [Matrix.mul_assoc]; rfl
  have hM_map : M.map (algebraMap 𝒪[F] F) = ((π : F) ^ m) • (g : Matrix (Fin n) (Fin n) F) := by
    rw [Matrix.map_mul, Matrix.map_mul, hd_mat, hK₁m, hK₂m,
      congrArg (fun X : GL (Fin n) F ↦ (X : Matrix (Fin n) (Fin n) F)) hdiag]
    simp only [Units.val_mul, Matrix.mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  have hKW_det : IsUnit (K₁ * (Wgl : Matrix (Fin n) (Fin n) 𝒪[F])).det :=
    Matrix.det_mul K₁ _ ▸ hK₁.mul ((Matrix.isUnit_iff_isUnit_det _).mp Wgl.isUnit)
  have hWK_det : IsUnit ((↑Wgl⁻¹ : Matrix (Fin n) (Fin n) 𝒪[F]) * K₂).det :=
    Matrix.det_mul _ K₂ ▸ ((Matrix.isUnit_iff_isUnit_det _).mp Wgl⁻¹.isUnit).mul hK₂
  let L := (K₁ * (Wgl : Matrix (Fin n) (Fin n) 𝒪[F]))⁻¹
  let Q := ((↑Wgl⁻¹ : Matrix (Fin n) (Fin n) 𝒪[F]) * K₂)⁻¹
  have hL_unit : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.isUnit_nonsing_inv_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hKW_det))
  have hQ_unit : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.isUnit_nonsing_inv_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hWK_det))
  have hsnf_eq : L * M * Q = Matrix.diagonal d_rev := by
    calc L * M * Q =
        (L * (K₁ * (Wgl : Matrix (Fin n) (Fin n) 𝒪[F]))) * Matrix.diagonal d_rev *
          (((↑Wgl⁻¹ : Matrix (Fin n) (Fin n) 𝒪[F]) * K₂) * Q) := by
          rw [hM_O]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal d_rev := by
          rw [Matrix.nonsing_inv_mul _ hKW_det, Matrix.one_mul,
            Matrix.mul_nonsing_inv _ hWK_det, Matrix.mul_one]
  have hv_d (i : Fin n) : _root_.IsDiscreteValuationRing.addVal 𝒪[F] (d_rev i) =
      ((Multiplicative.toAdd lam.val (Fin.rev i) + m).toNat : ℕ∞) := by
    have hx := addVal_eq_toNat_normalizedValuation hπ hϖ_irr hϖ_eq (d_rev i)
      (π ^ (Multiplicative.toAdd lam.val (Fin.rev i) + m)) (Units.val_zpow_eq_zpow_val _ _).symm
    rwa [map_zpow, toAdd_zpow, (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd, smul_eq_mul,
      _root_.mul_one] at hx
  have hd_dvd : ∀ ⦃i j : Fin n⦄, i ≤ j → d_rev i ∣ d_rev j := fun i j hij ↦ by
    rw [← _root_.IsDiscreteValuationRing.addVal_le_iff_dvd, hv_d i, hv_d j]
    exact Nat.cast_le.mpr (by have := lam.antitone (Fin.rev_le_rev.mpr hij); omega)
  have hv_sum (k : ℕ) (hk : k ≤ n) :
      (TauCeti.prefixSum k fun i ↦ _root_.IsDiscreteValuationRing.addVal 𝒪[F] (d_rev i)) =
        (∑ i : Fin k,
          ((Multiplicative.toAdd lam.val (Fin.rev (Fin.castLE hk i)) + m).toNat : ℕ) : ℕ∞) := by
    rw [TauCeti.prefixSum_eq_sum_castLE hk]; exact Finset.sum_congr rfl fun i _ ↦ hv_d _
  refine ⟨M, hM_map, fun k hk ↦ ⟨?_, fun f₁ g₁ ↦ ?_⟩⟩
  · obtain ⟨f₁, g₁, hfg⟩ :=
      Matrix.exists_valuation_det_submatrix_eq_prefixSum_of_mul_mul_eq_diagonal
        (v := _root_.IsDiscreteValuationRing.addVal 𝒪[F]) (fun _ ↦ bot_le)
        hL_unit hQ_unit hd_dvd hsnf_eq hk
    exact ⟨f₁, g₁, hfg.trans (hv_sum k hk)⟩
  · rw [← hv_sum k hk]
    exact Matrix.prefixSum_le_valuation_det_submatrix_of_mul_mul_eq_diagonal
      (v := _root_.IsDiscreteValuationRing.addVal 𝒪[F]) (fun _ ↦ bot_le)
      hL_unit hQ_unit hd_dvd hsnf_eq hk f₁ g₁

/-- A diagonal Cartan matrix `cartanDiag π lam` has integral entries iff `0 ≤ lam i` for all `i`.
-/
theorem cartanDiag_mem_integralMatrixSubring_iff {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (lam : Multiplicative (Fin n → ℤ)) :
    (cartanDiag π lam : Matrix (Fin n) (Fin n) F) ∈ integralMatrixSubring F n ↔
      ∀ i : Fin n, 0 ≤ Multiplicative.toAdd lam i := by
  rw [mem_integralMatrixSubring_iff]; refine ⟨fun h i ↦ ?_, fun h i j ↦ ?_⟩
  · have hii := h i i
    rw [coe_cartanDiag, Matrix.diagonal_apply_eq,
      show (π : F) ^ Multiplicative.toAdd lam i =
        ((π ^ Multiplicative.toAdd lam i : Fˣ) : F) from (Units.val_zpow_eq_zpow_val _ _).symm,
      TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg, map_zpow, toAdd_zpow,
      (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd, smul_eq_mul, _root_.mul_one] at hii
    exact hii
  · rw [coe_cartanDiag, Matrix.diagonal_apply]; split_ifs with hij
    · subst hij
      rw [show (π : F) ^ Multiplicative.toAdd lam i =
          ((π ^ Multiplicative.toAdd lam i : Fˣ) : F) from (Units.val_zpow_eq_zpow_val _ _).symm,
        TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg, map_zpow, toAdd_zpow,
        (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd, smul_eq_mul, _root_.mul_one]
      exact h i
    · exact zero_mem _

/-- **Integral Cartan characterization**: for `g ∈ K₀ π^λ K₀`, `g ∈ M_n(𝒪[F])` if and only if
every coordinate `λ_i ≥ 0`, and in that case `v(det g) = ∑ i, λ_i`. -/
theorem mem_integralMatrixSubring_doubleCoset_iff {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) {lam : HeckeCosetModule.DominantCoweight n}
    {g : GL (Fin n) F} (hg : g ∈ cartanDoubleCosetSet π lam) :
    ((g : Matrix (Fin n) (Fin n) F) ∈ integralMatrixSubring F n ↔
      ∀ i : Fin n, 0 ≤ Multiplicative.toAdd lam.val i) ∧
    TauCeti.normalizedValuation F (det g) =
      Multiplicative.ofAdd (∑ i : Fin n, Multiplicative.toAdd lam.val i) := by
  obtain ⟨k₁, hk₁, k₂, hk₂, hgeq⟩ := (mem_cartanDoubleCosetSet_iff π lam g).mp hg
  have hdet : TauCeti.normalizedValuation F (det g) =
      Multiplicative.ofAdd (∑ i : Fin n, Multiplicative.toAdd lam.val i) := by
    rw [hgeq, map_mul, map_mul, map_mul, map_mul,
      normalizedValuation_det_integral_eq_one hk₁,
      normalizedValuation_det_integral_eq_one hk₂, one_mul, mul_one,
      normalizedValuation_det_cartanDiag hπ]
  refine ⟨⟨fun hg_int ↦ ?_, fun hnn ↦ ?_⟩, hdet⟩
  · cases n with
    | zero => intro i; exact i.elim0
    | succ m' =>
      let m : ℕ := Finset.univ.sup fun i : Fin (m' + 1) ↦ (-Multiplicative.toAdd lam.val i).toNat
      have hm (i : Fin (m' + 1)) : 0 ≤ Multiplicative.toAdd lam.val i + (m : ℤ) := by
        have := Finset.le_sup (f := fun i : Fin (m' + 1) ↦ (-Multiplicative.toAdd lam.val i).toNat)
          (Finset.mem_univ i)
        omega
      obtain ⟨M, hM_map, hpref⟩ := addVal_minor_bound_of_mem_cartanDoubleCoset hπ hg hm
      obtain ⟨f₁, g₁, hf₁⟩ := (hpref 1 (Nat.succ_pos m')).1
      obtain ⟨ϖ, hϖ_irr, hϖ_eq⟩ :=
        (TauCeti.isUniformizer_iff_exists_irreducible (K := F) π).mp hπ
      have hM_entry_le : ((m : ℕ) : ℕ∞) ≤
          _root_.IsDiscreteValuationRing.addVal 𝒪[F] (M.submatrix f₁ g₁).det := by
        have hdet1 : (M.submatrix f₁ g₁).det = M (f₁ 0) (g₁ 0) := by
          rw [Matrix.det_fin_one]; rfl
        rw [hdet1]
        have hpow_eq : (M (f₁ 0) (g₁ 0) : F) =
            (π : F) ^ m * (g : Matrix (Fin (m' + 1)) (Fin (m' + 1)) F) (f₁ 0) (g₁ 0) := by
          exact congrFun (congrFun hM_map (f₁ 0)) (g₁ 0)
        have hmem_g := (mem_integralMatrixSubring_iff).mp hg_int (f₁ 0) (g₁ 0)
        have hdiv : (ϖ : 𝒪[F]) ^ m ∣ M (f₁ 0) (g₁ 0) := by
          refine ⟨⟨_, hmem_g⟩, Subtype.ext ?_⟩
          change (M (f₁ 0) (g₁ 0) : F) = ((ϖ : F) ^ m) * _
          rw [hϖ_eq, hpow_eq]
        have hle := (_root_.IsDiscreteValuationRing.addVal_le_iff_dvd).mpr hdiv
        rwa [(_root_.IsDiscreteValuationRing.addVal 𝒪[F]).map_pow,
          _root_.IsDiscreteValuationRing.addVal_uniformizer hϖ_irr, nsmul_eq_mul,
          _root_.mul_one] at hle
      rw [hf₁, Fin.sum_univ_one] at hM_entry_le
      have hnat := Nat.cast_le (α := ℕ∞).mp hM_entry_le
      have hlast_nn : 0 ≤ Multiplicative.toAdd lam.val (Fin.last m') := by
        have hrev : Fin.rev (Fin.castLE (Nat.succ_pos m') (0 : Fin 1)) = Fin.last m' := rfl
        rw [hrev] at hnat
        have hmlast := hm (Fin.last m')
        omega
      intro i
      exact le_trans hlast_nn (lam.antitone (Fin.le_last i))
  · have hdiag_int := (cartanDiag_mem_integralMatrixSubring_iff hπ lam.val).mpr hnn
    rw [mem_integralMatrixSubring_iff] at hdiag_int ⊢
    intro i j
    rw [hgeq]; simp only [Units.val_mul, Matrix.mul_apply]
    exact sum_mem fun r _ ↦ mul_mem (sum_mem fun s _ ↦ mul_mem (hk₁.1 i s) (hdiag_int s r))
      (hk₂.1 r j)

end CartanPartition

/-! ### 2. Iwasawa `B(F) = T(F) ⋉ N(F)` Decomposition and Uniqueness -/

section IwasawaBorelAlgebraic

variable {F : Type*} [Field F] [ValuativeRel F]

variable (F) in
/-- The integral upper-triangular subgroup `B(𝒪[F]) = B(F) ∩ GL_n(𝒪[F])` of
`TauCeti.upperTriangularGroup (Fin n) F`. -/
noncomputable def integralUpperTriangularSubgroup (n : ℕ) :
    Subgroup (TauCeti.upperTriangularGroup (Fin n) F) :=
  (integralSubgroup (Fin n) 𝒪[F]).subgroupOf (TauCeti.upperTriangularGroup (Fin n) F)

/-- Membership in `integralUpperTriangularSubgroup F n`. -/
@[simp, grind =]
theorem mem_integralUpperTriangularSubgroup_iff {n : ℕ}
    (b : TauCeti.upperTriangularGroup (Fin n) F) :
    b ∈ integralUpperTriangularSubgroup F n ↔
      (b : GL (Fin n) F) ∈ integralSubgroup (Fin n) 𝒪[F] := Iff.rfl

variable (F) in
/-- The integral upper-unitriangular subgroup `N(𝒪[F]) = N(F) ∩ GL_n(𝒪[F])` of
`TauCeti.upperUnitriangularGroup (Fin n) F`. -/
noncomputable def integralUpperUnitriangularSubgroup (n : ℕ) :
    Subgroup (TauCeti.upperUnitriangularGroup (Fin n) F) :=
  (integralSubgroup (Fin n) 𝒪[F]).subgroupOf (TauCeti.upperUnitriangularGroup (Fin n) F)

/-- Membership in `integralUpperUnitriangularSubgroup F n`. -/
@[simp, grind =]
theorem mem_integralUpperUnitriangularSubgroup_iff {n : ℕ}
    (u : TauCeti.upperUnitriangularGroup (Fin n) F) :
    u ∈ integralUpperUnitriangularSubgroup F n ↔
      (u : GL (Fin n) F) ∈ integralSubgroup (Fin n) 𝒪[F] := Iff.rfl

/-- Entrywise membership characterization for `integralUpperUnitriangularSubgroup F n`. -/
theorem mem_integralUpperUnitriangularSubgroup_iff_entries {n : ℕ}
    (u : TauCeti.upperUnitriangularGroup (Fin n) F) :
    u ∈ integralUpperUnitriangularSubgroup F n ↔
      ∀ i j : Fin n, i < j → ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j ∈ 𝒪[F] := by
  refine ⟨fun hu i j _ ↦ hu.1 i j, fun hij ↦ ?_⟩
  have hmat_int : ∀ (v : TauCeti.upperUnitriangularGroup (Fin n) F),
      (∀ i j : Fin n, i < j → ((v : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j ∈ 𝒪[F]) →
      ∀ i j, ((v : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j ∈ 𝒪[F] := by
    intro v hv i j
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hv i j hlt
    · rw [TauCeti.UpperUnitriangularGroup.apply_diag]; exact one_mem _
    · rw [(TauCeti.UpperUnitriangularGroup.isUpperTriangular v) hgt]; exact zero_mem _
  have hinv_int : ∀ i j : Fin n, i < j →
      (((u⁻¹ : TauCeti.upperUnitriangularGroup (Fin n) F) : GL (Fin n) F) :
        Matrix (Fin n) (Fin n) F) i j ∈ 𝒪[F] := by
    let u₀_mat : Matrix (Fin n) (Fin n) 𝒪[F] := Matrix.of fun i j ↦
      ⟨((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j, hmat_int u hij i j⟩
    have hu₀_uni : u₀_mat.IsUpperUnitriangular := by
      rw [Matrix.isUpperUnitriangular_def]
      refine ⟨fun i j hji ↦ Subtype.ext ((TauCeti.UpperUnitriangularGroup.isUpperTriangular u) hji),
        fun i ↦ Subtype.ext (TauCeti.UpperUnitriangularGroup.apply_diag u i)⟩
    let u₀_gl : TauCeti.upperUnitriangularGroup (Fin n) 𝒪[F] :=
      ⟨hu₀_uni.toGL, TauCeti.UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hu₀_uni⟩
    have hu_eq : u = TauCeti.UpperUnitriangularGroup.map (algebraMap 𝒪[F] F) u₀_gl := by
      apply TauCeti.UpperUnitriangularGroup.ext; intro i j _
      rw [TauCeti.UpperUnitriangularGroup.map_apply]
      change ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j =
        (algebraMap 𝒪[F] F) ((u₀_gl : GL (Fin n) 𝒪[F]).val i j)
      rw [Matrix.IsUpperUnitriangular.coe_toGL]; rfl
    have hinv_eq : u⁻¹ = TauCeti.UpperUnitriangularGroup.map (algebraMap 𝒪[F] F) u₀_gl⁻¹ := by
      rw [hu_eq, map_inv]
    intro i j _; rw [hinv_eq, TauCeti.UpperUnitriangularGroup.map_apply]
    exact Subtype.prop _
  exact ⟨hmat_int u hij, hmat_int u⁻¹ hinv_int⟩

end IwasawaBorelAlgebraic

section IwasawaBorel

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Every upper-triangular element `b ∈ B(F)` factors uniquely as `diag(b) * u` with
`u ∈ N(F) = upperUnitriangularGroup (Fin n) F`. -/
theorem existsUnique_diag_mul_upperUnitriangular {n : ℕ}
    (b : TauCeti.upperTriangularGroup (Fin n) F) :
    ∃! p : (Fin n → Fˣ) × TauCeti.upperUnitriangularGroup (Fin n) F,
      (b : GL (Fin n) F) = TauCeti.diagGL p.1 * (p.2 : GL (Fin n) F) := by
  let t : Fin n → Fˣ := TauCeti.UpperTriangularGroup.diag b
  let u_gl : GL (Fin n) F := (TauCeti.diagGL t)⁻¹ * (b : GL (Fin n) F)
  have hu_mem : u_gl ∈ TauCeti.upperUnitriangularGroup (Fin n) F := by
    let u_tri : TauCeti.upperTriangularGroup (Fin n) F :=
      (TauCeti.UpperTriangularGroup.diagonalHom t)⁻¹ * b
    have hu_tri : (u_tri : GL (Fin n) F) = u_gl := by
      simp [u_tri, u_gl, TauCeti.UpperTriangularGroup.coe_diagonalHom]
    rw [← hu_tri, ← TauCeti.UpperTriangularGroup.diag_eq_one_iff]
    simp [u_tri, t, map_mul, map_inv]
  refine ⟨⟨t, ⟨u_gl, hu_mem⟩⟩, ?_, ?_⟩
  · change (b : GL (Fin n) F) = TauCeti.diagGL t * u_gl
    dsimp [u_gl]; group
  · rintro ⟨t', u'⟩ hbu'
    have hdiag_eq : t' = t := by
      let u'_tri : TauCeti.upperTriangularGroup (Fin n) F :=
        ⟨u', TauCeti.UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup u'.2⟩
      let b' : TauCeti.upperTriangularGroup (Fin n) F :=
        TauCeti.UpperTriangularGroup.diagonalHom t' * u'_tri
      have hb'_eq : b' = b := Subtype.ext (by
        change (TauCeti.UpperTriangularGroup.diagonalHom t' : GL (Fin n) F) *
          (u' : GL (Fin n) F) = b
        rw [TauCeti.UpperTriangularGroup.coe_diagonalHom]; exact hbu'.symm)
      have hdt := congrArg TauCeti.UpperTriangularGroup.diag hb'_eq
      have hu'_diag : TauCeti.UpperTriangularGroup.diag u'_tri = 1 :=
        TauCeti.UpperTriangularGroup.diag_eq_one_iff.mpr u'.2
      simpa [b', map_mul, TauCeti.UpperTriangularGroup.diag_diagonalHom, hu'_diag, mul_one, t]
        using hdt
    subst hdiag_eq
    have hu'_eq : (u' : GL (Fin n) F) = u_gl := by
      dsimp [u_gl]; rw [hbu']; group
    exact Prod.ext rfl (Subtype.ext hu'_eq)

/-- **Split Iwasawa decomposition `GL_n(F) = T(F) N(F) K₀`**: every `g : GL (Fin n) F` factors
as `diagGL t * u * k` with `t : Fin n → Fˣ`, `u ∈ upperUnitriangularGroup (Fin n) F`, and
`k ∈ K₀`. -/
theorem exists_iwasawa_diag_mul_upperUnitriangular (n : ℕ) (g : GL (Fin n) F) :
    ∃ (t : Fin n → Fˣ) (u : TauCeti.upperUnitriangularGroup (Fin n) F),
      ∃ k ∈ integralSubgroup (Fin n) 𝒪[F],
        g = TauCeti.diagGL t * (u : GL (Fin n) F) * k := by
  obtain ⟨b, hb, k, hk, rfl⟩ := exists_iwasawa_upper F n g
  obtain ⟨⟨t, u⟩, htu, -⟩ := existsUnique_diag_mul_upperUnitriangular ⟨b, hb⟩
  exact ⟨t, u, k, hk, by rw [← htu]⟩

/-- **Iwasawa coweight uniqueness**: if `b₁ * k₁ = b₂ * k₂` with `b₁, b₂ ∈ B(F)` and `k₁, k₂ ∈ K₀`,
then `b₂⁻¹ * b₁ ∈ B(F) ∩ K₀` and `coweightHom F n b₁ = coweightHom F n b₂`. -/
theorem iwasawa_coweight_unique {n : ℕ}
    {b₁ b₂ : TauCeti.upperTriangularGroup (Fin n) F}
    {k₁ k₂ : GL (Fin n) F} (hk₁ : k₁ ∈ integralSubgroup (Fin n) 𝒪[F])
    (hk₂ : k₂ ∈ integralSubgroup (Fin n) 𝒪[F])
    (heq : (b₁ : GL (Fin n) F) * k₁ = (b₂ : GL (Fin n) F) * k₂) :
    ((b₂⁻¹ * b₁ : TauCeti.upperTriangularGroup (Fin n) F) : GL (Fin n) F) ∈
        integralSubgroup (Fin n) 𝒪[F] ∧
      coweightHom F n b₁ = coweightHom F n b₂ := by
  have hmem : ((b₂⁻¹ * b₁ : TauCeti.upperTriangularGroup (Fin n) F) : GL (Fin n) F) ∈
      integralSubgroup (Fin n) 𝒪[F] := by
    have h1 : (b₂ : GL (Fin n) F)⁻¹ * (b₁ : GL (Fin n) F) = k₂ * k₁⁻¹ := by
      calc (b₂ : GL (Fin n) F)⁻¹ * (b₁ : GL (Fin n) F)
          = (b₂ : GL (Fin n) F)⁻¹ * ((b₁ : GL (Fin n) F) * k₁) * k₁⁻¹ := by group
        _ = (b₂ : GL (Fin n) F)⁻¹ * ((b₂ : GL (Fin n) F) * k₂) * k₁⁻¹ := by rw [heq]
        _ = k₂ * k₁⁻¹ := by group
    change (b₂ : GL (Fin n) F)⁻¹ * (b₁ : GL (Fin n) F) ∈ integralSubgroup (Fin n) 𝒪[F]
    rw [h1]
    exact (integralSubgroup (Fin n) 𝒪[F]).mul_mem hk₂ ((integralSubgroup (Fin n) 𝒪[F]).inv_mem hk₁)
  refine ⟨hmem, ?_⟩
  have hker : b₂⁻¹ * b₁ ∈ (coweightHom F n).ker :=
    integralSubgroup_le_ker_coweightHom (F := F) n hmem
  rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at hker
  exact hker.symm

/-- `integralUpperTriangularSubgroup F n` is open in `TauCeti.upperTriangularGroup (Fin n) F`. -/
theorem isOpen_integralUpperTriangularSubgroup (n : ℕ) :
    IsOpen (integralUpperTriangularSubgroup F n :
      Set (TauCeti.upperTriangularGroup (Fin n) F)) :=
  (isOpen_integralSubgroup (F := F) n).preimage continuous_subtype_val

/-- `TauCeti.upperUnitriangularGroup (Fin n) F` is closed in `GL (Fin n) F`. -/
theorem isClosed_upperUnitriangularGroup (n : ℕ) :
    IsClosed (TauCeti.upperUnitriangularGroup (Fin n) F : Set (GL (Fin n) F)) := by
  have heq : (TauCeti.upperUnitriangularGroup (Fin n) F : Set (GL (Fin n) F)) =
      (⋂ i : Fin n, ⋂ j : Fin n,
        if j < i then (fun g : GL (Fin n) F ↦ (g : Matrix (Fin n) (Fin n) F) i j) ⁻¹' {0}
        else Set.univ) ∩
      (⋂ i : Fin n, (fun g : GL (Fin n) F ↦ (g : Matrix (Fin n) (Fin n) F) i i) ⁻¹' {1}) := by
    ext g; simp only [SetLike.mem_coe, TauCeti.UpperUnitriangularGroup.mem_iff,
      Matrix.isUpperUnitriangular_def, Matrix.IsUpperTriangular, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨htri, hdiag⟩; refine ⟨fun i j ↦ ?_, hdiag⟩
      split_ifs with hji
      · exact htri hji
      · trivial
    · rintro ⟨htri, hdiag⟩; refine ⟨fun {i j} hji ↦ ?_, hdiag⟩
      have hij := htri i j
      split_ifs at hij with h
      · exact hij
      · exact absurd hji h
  rw [heq]
  refine IsClosed.inter
    (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_)
    (isClosed_iInter fun i ↦ isClosed_singleton.preimage
      ((continuous_id.matrix_elem i i).comp Units.continuous_val))
  split_ifs
  · exact isClosed_singleton.preimage ((continuous_id.matrix_elem i j).comp Units.continuous_val)
  · exact isClosed_univ

/-- `integralUpperUnitriangularSubgroup F n` is open in `TauCeti.upperUnitriangularGroup (Fin n) F`.
-/
theorem isOpen_integralUpperUnitriangularSubgroup (n : ℕ) :
    IsOpen (integralUpperUnitriangularSubgroup F n :
      Set (TauCeti.upperUnitriangularGroup (Fin n) F)) :=
  (isOpen_integralSubgroup (F := F) n).preimage continuous_subtype_val

/-- `integralUpperUnitriangularSubgroup F n` is compact in
`TauCeti.upperUnitriangularGroup (Fin n) F`. -/
theorem isCompact_integralUpperUnitriangularSubgroup (n : ℕ) :
    IsCompact (integralUpperUnitriangularSubgroup F n :
      Set (TauCeti.upperUnitriangularGroup (Fin n) F)) := by
  rw [Topology.IsInducing.subtypeVal.isCompact_iff]
  have himg : (Subtype.val : TauCeti.upperUnitriangularGroup (Fin n) F → GL (Fin n) F) ''
      (integralUpperUnitriangularSubgroup F n :
        Set (TauCeti.upperUnitriangularGroup (Fin n) F)) =
      (TauCeti.upperUnitriangularGroup (Fin n) F : Set (GL (Fin n) F)) ∩
        (integralSubgroup (Fin n) 𝒪[F] : Set (GL (Fin n) F)) := by
    ext g; exact ⟨fun ⟨⟨_, h1⟩, h2, h⟩ ↦ h ▸ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨g, h1⟩, h2, rfl⟩⟩
  change IsCompact ((Subtype.val : TauCeti.upperUnitriangularGroup (Fin n) F → GL (Fin n) F) ''
    (integralUpperUnitriangularSubgroup F n : Set (TauCeti.upperUnitriangularGroup (Fin n) F)))
  rw [himg]
  exact (isCompact_integralSubgroup (F := F) n).inter_left (isClosed_upperUnitriangularGroup n)

end IwasawaBorel

/-! ### 3. Weyl Vector `2ρ`, Borel Modular Character `δ_B`, and `δ_B^{1/2}` -/

section BorelModularCharacter

/-- The sum of positive roots `2ρ = (n - 1, n - 3, ..., -(n - 1))` for `GL_n`. -/
def twoRho (n : ℕ) : Fin n → ℤ := fun i ↦ (n : ℤ) - 1 - 2 * (i : ℤ)

/-- Definitional unfolding of `twoRho`. -/
theorem twoRho_def (n : ℕ) (i : Fin n) : twoRho n i = (n : ℤ) - 1 - 2 * (i : ℤ) := by
  dsimp only [twoRho]

/-- Evaluation of `twoRho` in 1-based indexing `n + 1 - 2(i + 1)`. -/
@[simp, grind =]
theorem twoRho_apply (n : ℕ) (i : Fin n) :
    twoRho n i = (n : ℤ) + 1 - 2 * ((i : ℤ) + 1) := by
  rw [twoRho_def]; ring

/-- The pairing `⟨2ρ, μ⟩ = ∑_{i=0}^{n-1} (n - 1 - 2i) μ_i` on `Multiplicative (Fin n → ℤ)`. -/
def twoRhoPairing {n : ℕ} (μ : Multiplicative (Fin n → ℤ)) : ℤ :=
  ∑ i : Fin n, twoRho n i * Multiplicative.toAdd μ i

/-- Definitional unfolding of `twoRhoPairing`. -/
theorem twoRhoPairing_def {n : ℕ} (μ : Multiplicative (Fin n → ℤ)) :
    twoRhoPairing μ = ∑ i : Fin n, twoRho n i * Multiplicative.toAdd μ i := by
  dsimp only [twoRhoPairing]

/-- `twoRhoPairing` vanishes at `1`. -/
@[simp]
theorem twoRhoPairing_one (n : ℕ) : twoRhoPairing (1 : Multiplicative (Fin n → ℤ)) = 0 := by
  simp [twoRhoPairing]

/-- `twoRhoPairing` is additive on `Multiplicative (Fin n → ℤ)`. -/
@[simp]
theorem twoRhoPairing_mul {n : ℕ} (μ ν : Multiplicative (Fin n → ℤ)) :
    twoRhoPairing (μ * ν) = twoRhoPairing μ + twoRhoPairing ν := by
  simp [twoRhoPairing, mul_add, Finset.sum_add_distrib]

/-- `twoRhoPairing` negates on inverses. -/
@[simp]
theorem twoRhoPairing_inv {n : ℕ} (μ : Multiplicative (Fin n → ℤ)) :
    twoRhoPairing μ⁻¹ = -twoRhoPairing μ := by
  simp [twoRhoPairing, Finset.sum_neg_distrib]

/-- Explicit 1-based sum formula `∑_{i=0}^{n-1} (n + 1 - 2(i + 1)) μ_i` for `twoRhoPairing`. -/
theorem twoRhoPairing_eq_one_based {n : ℕ} (μ : Multiplicative (Fin n → ℤ)) :
    twoRhoPairing μ = ∑ i : Fin n, ((n : ℤ) + 1 - 2 * ((i : ℤ) + 1)) * Multiplicative.toAdd μ i :=
  Finset.sum_congr rfl fun i _ ↦ by rw [twoRho_apply]

/-- Root-pair expansion `⟨2ρ, μ⟩ = ∑_{i < j} (μ_i - μ_j)` for all `n : ℕ`. -/
theorem twoRhoPairing_eq_sum_lt {n : ℕ} (μ : Multiplicative (Fin n → ℤ)) :
    twoRhoPairing μ =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
        (Multiplicative.toAdd μ i - Multiplicative.toAdd μ j) := by
  set g : Fin n → ℤ := Multiplicative.toAdd μ
  have hswap (i : Fin n) :
      (∑ j ∈ Finset.univ.filter (i < ·), (g i - g j)) =
        ((n - 1 - i.1 : ℕ) : ℤ) * g i - ∑ j ∈ Finset.univ.filter (i < ·), g j := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      show (Finset.univ.filter (i < ·)).card = n - 1 - i.1 by
        have hset : Finset.univ.filter (i < ·) = Finset.Ioi i := by ext; simp
        rw [hset, Fin.card_Ioi]]
  simp_rw [hswap, Finset.sum_sub_distrib]
  have hrev : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), g j) =
      ∑ j : Fin n, (j.1 : ℤ) * g j := by
    have hcomm : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), g j) =
        ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (· < j), g j := by
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    rw [hcomm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul,
      show (Finset.univ.filter (· < j)).card = j.1 by
        have hset : Finset.univ.filter (· < j) = Finset.Iio j := by ext; simp
        rw [hset, Fin.card_Iio]]
  rw [hrev, ← Finset.sum_sub_distrib, twoRhoPairing_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hle : i.1 ≤ n - 1 := Nat.le_pred_of_lt i.isLt
  have hn1 : 1 ≤ n := Nat.one_le_of_lt i.isLt
  rw [Int.ofNat_sub hle, Int.ofNat_sub hn1, twoRho_def]; ring

/-- For any dominant coweight `lam`, `0 ≤ twoRhoPairing lam.val`. -/
theorem twoRhoPairing_nonneg_of_dominant {n : ℕ} (lam : HeckeCosetModule.DominantCoweight n) :
    0 ≤ twoRhoPairing lam.val := by
  rw [twoRhoPairing_eq_sum_lt]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j hj ↦ ?_
  exact sub_nonneg.mpr (lam.antitone ((Finset.mem_filter.mp hj).2).le)

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private noncomputable def residueCardUnit : ℂˣ :=
  Units.mk0 (Nat.card 𝓀[F] : ℂ) (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

private noncomputable def sqrtResidueUnit : ℂˣ :=
  have hpos : (0 : ℝ) < Real.sqrt (Nat.card 𝓀[F] : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)
  Units.mk0 ((Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℝ) : ℂ) (Complex.ofReal_ne_zero.mpr hpos.ne')

/-- Modular half-character `δ_{1/2}(λ) = (√q)^{- ∑_{i < j} (λ_i - λ_j)}` in `ℂˣ`, where
`q = Nat.card 𝓀[F]` is the residue field cardinality. -/
noncomputable def modularHalfChar (n : ℕ) : Multiplicative (Fin n → ℤ) →* ℂˣ where
  toFun lam :=
    (sqrtResidueUnit F) ^ (-∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
      (Multiplicative.toAdd lam i - Multiplicative.toAdd lam j))
  map_one' := by simp
  map_mul' a b := by
    rw [show (-∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
        (Multiplicative.toAdd (a * b) i - Multiplicative.toAdd (a * b) j)) =
      (-∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
        (Multiplicative.toAdd a i - Multiplicative.toAdd a j)) +
      (-∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
        (Multiplicative.toAdd b i - Multiplicative.toAdd b j)) by
      simp only [toAdd_mul, Pi.add_apply, ← Finset.sum_add_distrib, ← neg_add]
      refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
      ring, _root_.zpow_add]

/-- Explicit formula for `modularHalfChar F n lam`. -/
theorem modularHalfChar_apply (n : ℕ) (lam : Multiplicative (Fin n → ℤ)) :
    (modularHalfChar F n lam : ℂ) =
      ((Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (-∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
        (Multiplicative.toAdd lam i - Multiplicative.toAdd lam j))) := by
  dsimp [modularHalfChar]; rw [Units.val_zpow_eq_zpow_val]; rfl

/-- The Borel modular character `δ_B` evaluated on coweights `μ : Multiplicative (Fin n → ℤ)`:
`δ_B(π^μ) = q^{-∑_i (n + 1 - 2(i + 1)) μ_i}`, where `q = Nat.card 𝓀[F]`. -/
noncomputable def borelModularCharWeight (n : ℕ) : Multiplicative (Fin n → ℤ) →* ℂˣ where
  toFun μ := residueCardUnit F ^ (-twoRhoPairing μ)
  map_one' := by simp
  map_mul' μ ν := by
    rw [twoRhoPairing_mul, neg_add, _root_.zpow_add]

/-- Explicit value of `borelModularCharWeight F n μ` in `ℂ`. -/
@[simp, grind =]
theorem borelModularCharWeight_apply (n : ℕ) (μ : Multiplicative (Fin n → ℤ)) :
    (borelModularCharWeight F n μ : ℂ) =
      (Nat.card 𝓀[F] : ℂ) ^ (-twoRhoPairing μ) := by
  dsimp [borelModularCharWeight]; rw [Units.val_zpow_eq_zpow_val]; rfl

/-- The Borel modular character `δ_B : B(F) →* ℂˣ` on the upper-triangular Borel subgroup
`TauCeti.upperTriangularGroup (Fin n) F`, defined by `δ_B(b) = ∏_{i < j} |b_{ii} / b_{jj}|_F`. -/
noncomputable def borelModularChar (n : ℕ) :
    TauCeti.upperTriangularGroup (Fin n) F →* ℂˣ :=
  (borelModularCharWeight F n).comp (coweightHom F n)

/-- Definitional unfolding of `borelModularChar`. -/
theorem borelModularChar_def (n : ℕ) :
    borelModularChar F n = (borelModularCharWeight F n).comp (coweightHom F n) := by
  dsimp only [borelModularChar]

/-- Explicit formula for `borelModularChar` on `diag(π^{μ_i})`:
`δ_B(diag(π^{μ_i})) = q^{-∑_i (n + 1 - 2(i + 1)) μ_i}`. -/
theorem borelModularChar_diagonalHom_cartanDiag {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (μ : Multiplicative (Fin n → ℤ)) :
    (borelModularChar F n
        (TauCeti.UpperTriangularGroup.diagonalHom fun i ↦ π ^ (Multiplicative.toAdd μ i)) :
        ℂ) =
      (Nat.card 𝓀[F] : ℂ) ^
        (-∑ i : Fin n, ((n : ℤ) + 1 - 2 * ((i : ℤ) + 1)) * Multiplicative.toAdd μ i) := by
  have hc : coweightHom F n
      (TauCeti.UpperTriangularGroup.diagonalHom fun i ↦ π ^ (Multiplicative.toAdd μ i)) =
      μ := by
    apply Multiplicative.toAdd.injective; ext i
    rw [coweightHom_apply, TauCeti.UpperTriangularGroup.diag_diagonalHom, map_zpow, toAdd_zpow,
      (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd, smul_eq_mul, _root_.mul_one]
  rw [borelModularChar_def, MonoidHom.comp_apply, hc, borelModularCharWeight_apply,
    twoRhoPairing_eq_one_based]

/-- Product-of-roots formula `δ_B(b) = ∏_{i < j} |b_{ii} / b_{jj}|_F` on the upper-triangular Borel
subgroup `B(F)`. -/
theorem borelModularChar_eq_prod_normalizedAbsoluteValue {n : ℕ}
    (b : TauCeti.upperTriangularGroup (Fin n) F) :
    (borelModularChar F n b : ℂ) =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
        ((TauCeti.normalizedAbsoluteValue F
          (((TauCeti.UpperTriangularGroup.diag b i : Fˣ) : F) /
            ((TauCeti.UpperTriangularGroup.diag b j : Fˣ) : F)) : ℚ≥0) : ℂ) := by
  have hq : (Nat.card 𝓀[F] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hzpow_sum (s : Finset (Fin n)) (f : Fin n → ℤ) :
      (Nat.card 𝓀[F] : ℂ) ^ (∑ x ∈ s, f x) = ∏ x ∈ s, (Nat.card 𝓀[F] : ℂ) ^ f x := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, _root_.zpow_add₀ hq, Finset.prod_cons, ih]
  rw [borelModularChar_def, MonoidHom.comp_apply, borelModularCharWeight_apply,
    twoRhoPairing_eq_sum_lt, ← Finset.sum_neg_distrib, hzpow_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib, hzpow_sum]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hdiv : ((TauCeti.UpperTriangularGroup.diag b i : Fˣ) : F) /
      ((TauCeti.UpperTriangularGroup.diag b j : Fˣ) : F) =
      ((TauCeti.UpperTriangularGroup.diag b i * (TauCeti.UpperTriangularGroup.diag b j)⁻¹ :
        Fˣ) : F) := by
    simp [div_eq_mul_inv]
  rw [hdiv, TauCeti.normalizedAbsoluteValue_coe, map_mul, map_inv, toAdd_mul, toAdd_inv,
    coweightHom_apply, coweightHom_apply]
  simp only [NNRat.cast_zpow, NNRat.cast_natCast]
  congr 1

/-- Square-root relation `(modularHalfChar F n μ)² = borelModularCharWeight F n μ`. -/
@[simp]
theorem modularHalfChar_sq_eq_borelModularCharWeight (n : ℕ)
    (μ : Multiplicative (Fin n → ℤ)) :
    (modularHalfChar F n μ : ℂ) ^ 2 = (borelModularCharWeight F n μ : ℂ) := by
  have hsr_sq : ((Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ 2) = (Nat.card 𝓀[F] : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  rw [modularHalfChar_apply, borelModularCharWeight_apply, twoRhoPairing_eq_sum_lt,
    ← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, hsr_sq]

/-- `borelModularChar` is trivial on `B(F) ∩ K₀`. -/
theorem borelModularChar_eq_one_of_mem_integral {n : ℕ}
    {b : TauCeti.upperTriangularGroup (Fin n) F}
    (hb : (b : GL (Fin n) F) ∈ integralSubgroup (Fin n) 𝒪[F]) :
    borelModularChar F n b = 1 := by
  rw [borelModularChar_def, MonoidHom.comp_apply,
    MonoidHom.mem_ker.mp (integralSubgroup_le_ker_coweightHom (F := F) n hb), map_one]

end BorelModularCharacter

/-! ### 4. Elementary Upper-Unitriangular Transvections -/

section Transvections

variable {F : Type*} [Field F]

private lemma transvectionUnit_mem_upperUnitriangular {n : ℕ} {i j : Fin n} (hij : i < j)
    (c : F) :
    TauCeti.transvectionUnit hij.ne c ∈ TauCeti.upperUnitriangularGroup (Fin n) F := by
  rw [TauCeti.UpperUnitriangularGroup.mem_iff, TauCeti.coe_transvectionUnit,
    Matrix.isUpperUnitriangular_def]
  refine ⟨fun r s (hrs : s < r) ↦ ?_, fun r ↦ ?_⟩
  · simp only [Matrix.transvection, Matrix.add_apply, Matrix.single_apply,
      Matrix.one_apply_ne hrs.ne', zero_add]
    split_ifs with h
    · exact absurd hij (lt_asymm (h.1 ▸ h.2 ▸ hrs))
    · rfl
  · simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply]
    split_ifs with h
    · exact absurd hij (h.1 ▸ h.2 ▸ lt_irrefl _)
    · exact add_zero 1

/-- Elementary upper unitriangular transvection `I + c E_{i, j}` (`i < j`) as an element of
`TauCeti.upperUnitriangularGroup (Fin n) F`, wrapping `TauCeti.transvectionUnit`. -/
noncomputable def upperTransvectionUnit {n : ℕ} {i j : Fin n} (hij : i < j) (c : F) :
    TauCeti.upperUnitriangularGroup (Fin n) F :=
  ⟨TauCeti.transvectionUnit hij.ne c, transvectionUnit_mem_upperUnitriangular hij c⟩

/-- Definitional coercion of `upperTransvectionUnit hij c` to `TauCeti.transvectionUnit`. -/
theorem upperTransvectionUnit_def {n : ℕ} {i j : Fin n} (hij : i < j) (c : F) :
    (upperTransvectionUnit hij c : GL (Fin n) F) = TauCeti.transvectionUnit hij.ne c := by
  dsimp only [upperTransvectionUnit]

/-- Underlying matrix of `upperTransvectionUnit hij c`. -/
@[simp, grind =]
theorem coe_upperTransvectionUnit {n : ℕ} {i j : Fin n} (hij : i < j) (c : F) :
    ((upperTransvectionUnit hij c : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) =
      Matrix.transvection i j c :=
  TauCeti.coe_transvectionUnit hij.ne c

/-- Zero identity `upperTransvectionUnit hij 0 = 1`. -/
@[simp]
theorem upperTransvectionUnit_zero {n : ℕ} {i j : Fin n} (hij : i < j) :
    upperTransvectionUnit hij (0 : F) = 1 :=
  Subtype.ext (TauCeti.transvectionUnit_zero hij.ne)

/-- Addition law for elementary upper transvections
`upperTransvectionUnit hij a * upperTransvectionUnit hij b`. -/
@[simp]
theorem upperTransvectionUnit_mul {n : ℕ} {i j : Fin n} (hij : i < j) (a b : F) :
    upperTransvectionUnit hij a * upperTransvectionUnit hij b =
      upperTransvectionUnit hij (a + b) :=
  Subtype.ext (TauCeti.transvectionUnit_add hij.ne a b).symm

/-- Inverse of an elementary upper transvection `upperTransvectionUnit hij a`. -/
@[simp]
theorem upperTransvectionUnit_inv {n : ℕ} {i j : Fin n} (hij : i < j) (a : F) :
    (upperTransvectionUnit hij a)⁻¹ = upperTransvectionUnit hij (-a) :=
  Subtype.ext (TauCeti.transvectionUnit_inv hij.ne a)

/-- Integrality of `upperTransvectionUnit hij c` is equivalent to `c ∈ 𝒪[F]`. -/
theorem upperTransvectionUnit_mem_integral_iff [ValuativeRel F] {n : ℕ} {i j : Fin n}
    (hij : i < j) (c : F) :
    (upperTransvectionUnit hij c : GL (Fin n) F) ∈ integralSubgroup (Fin n) 𝒪[F] ↔ c ∈ 𝒪[F] := by
  refine ⟨fun h ↦ ?_, fun hc ↦ ⟨fun r s ↦ ?_, fun r s ↦ ?_⟩⟩
  · have hij_mem := h.1 i j
    rw [coe_upperTransvectionUnit, Matrix.transvection, Matrix.add_apply,
      Matrix.one_apply_ne hij.ne, Matrix.single_apply_same, zero_add] at hij_mem
    exact hij_mem
  · rw [coe_upperTransvectionUnit, Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply]
    exact add_mem (by split_ifs <;> [exact one_mem _; exact zero_mem _])
      (by split_ifs <;> [exact hc; exact zero_mem _])
  · rw [show ((upperTransvectionUnit hij c : GL (Fin n) F))⁻¹ =
        (upperTransvectionUnit hij (-c) : GL (Fin n) F) from
      congrArg Subtype.val (upperTransvectionUnit_inv hij c), coe_upperTransvectionUnit,
      Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    exact add_mem (by split_ifs <;> [exact one_mem _; exact zero_mem _])
      (by split_ifs <;> [exact neg_mem hc; exact zero_mem _])

end Transvections

/-! ### 5. Non-Degenerate Witness over `ℚ_[2]` -/

section CartanIwasawaWitness

/-- Concrete non-vacuity witness over `ℚ_[2]` verifying disjointness of Cartan double cosets,
integral versus non-integral double-coset characterization, non-integral transvections, and
exact Borel modular character / half-character values. -/
private theorem exists_cartan_iwasawa_borel_witness :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let π₂ : ℚ_[2]ˣ := Units.mk0 (2 : ℚ_[2]) (by norm_num)
    let lam₁ : HeckeCosetModule.DominantCoweight 2 :=
      ⟨Multiplicative.ofAdd ![1, 0], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
    let lam₂ : HeckeCosetModule.DominantCoweight 2 :=
      ⟨Multiplicative.ofAdd ![1, -1], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
    Disjoint (cartanDoubleCosetSet π₂ lam₁) (cartanDoubleCosetSet π₂ lam₂) ∧
      ((cartanDiag π₂ lam₁.val : GL (Fin 2) ℚ_[2]) : Matrix (Fin 2) (Fin 2) ℚ_[2]) ∈
        integralMatrixSubring ℚ_[2] 2 ∧
      ((cartanDiag π₂ lam₂.val : GL (Fin 2) ℚ_[2]) : Matrix (Fin 2) (Fin 2) ℚ_[2]) ∉
        integralMatrixSubring ℚ_[2] 2 ∧
      (upperTransvectionUnit (n := 2) (F := ℚ_[2]) Fin.zero_lt_one (1 / 2 : ℚ_[2]) :
        GL (Fin 2) ℚ_[2]) ∉ integralSubgroup (Fin 2) 𝒪[ℚ_[2]] ∧
      (borelModularChar ℚ_[2] 2
        (TauCeti.UpperTriangularGroup.diagonalHom ![π₂, 1]) : ℂ) = (2 : ℂ)⁻¹ ∧
      (modularHalfChar ℚ_[2] 2 lam₁.val : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let π₂ : ℚ_[2]ˣ := Units.mk0 (2 : ℚ_[2]) (by norm_num)
  have hπ₂ : TauCeti.IsUniformizer (K := ℚ_[2]) π₂ := TauCeti.Padic.isUniformizer_natCast_self 2
  let lam₁ : HeckeCosetModule.DominantCoweight 2 :=
    ⟨Multiplicative.ofAdd ![1, 0], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  let lam₂ : HeckeCosetModule.DominantCoweight 2 :=
    ⟨Multiplicative.ofAdd ![1, -1], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  have hne : lam₁ ≠ lam₂ := fun h ↦ by
    have := congrFun (congrArg Multiplicative.toAdd
      (congrArg HeckeCosetModule.DominantCoweight.val h)) 1
    simp [lam₁, lam₂] at this
  have hdisj := pairwiseDisjoint_cartanDoubleCosetSet hπ₂ (Set.mem_univ lam₁)
    (Set.mem_univ lam₂) hne
  have hint1 : ((cartanDiag π₂ lam₁.val : GL (Fin 2) ℚ_[2]) : Matrix (Fin 2) (Fin 2) ℚ_[2]) ∈
      integralMatrixSubring ℚ_[2] 2 :=
    (mem_integralMatrixSubring_doubleCoset_iff hπ₂
      (cartanDiag_mem_cartanDoubleCosetSet π₂ lam₁)).1.mpr
      fun i ↦ by fin_cases i <;> simp [lam₁]
  have hint2 : ((cartanDiag π₂ lam₂.val : GL (Fin 2) ℚ_[2]) : Matrix (Fin 2) (Fin 2) ℚ_[2]) ∉
      integralMatrixSubring ℚ_[2] 2 := by
    intro h
    have hn := (mem_integralMatrixSubring_doubleCoset_iff hπ₂
      (cartanDiag_mem_cartanDoubleCosetSet π₂ lam₂)).1.mp h 1
    simp [lam₂] at hn
  have htr : (upperTransvectionUnit (n := 2) (F := ℚ_[2]) Fin.zero_lt_one (1 / 2 : ℚ_[2]) :
      GL (Fin 2) ℚ_[2]) ∉ integralSubgroup (Fin 2) 𝒪[ℚ_[2]] := by
    rw [upperTransvectionUnit_mem_integral_iff,
      show (1 / 2 : ℚ_[2]) = ((π₂⁻¹ : ℚ_[2]ˣ) : ℚ_[2]) from by simp [π₂],
      TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg, map_inv, toAdd_inv,
      (TauCeti.isUniformizer_def π₂).mp hπ₂, toAdd_ofAdd]
    omega
  have hmod : (borelModularChar ℚ_[2] 2
      (TauCeti.UpperTriangularGroup.diagonalHom ![π₂, 1]) : ℂ) = (2 : ℂ)⁻¹ := by
    have hdiag : (fun i : Fin 2 ↦ π₂ ^ Multiplicative.toAdd lam₁.val i) = ![π₂, 1] := by
      ext i; fin_cases i <;> simp [lam₁]
    have hb := borelModularChar_diagonalHom_cartanDiag (F := ℚ_[2]) (n := 2) hπ₂ lam₁.val
    rw [hdiag, ← twoRhoPairing_eq_one_based, twoRhoPairing_eq_sum_lt,
      _root_.Padic.natCard_residueField] at hb
    have hexp : ∑ i : Fin 2, ∑ j ∈ Finset.univ.filter (i < ·),
        (Multiplicative.toAdd lam₁.val i - Multiplicative.toAdd lam₁.val j) = 1 := by
      have hf0 : Finset.univ.filter ((0 : Fin 2) < ·) = {1} := by decide
      have hf1 : Finset.univ.filter ((1 : Fin 2) < ·) = ∅ := by decide
      rw [Fin.sum_univ_two, hf0, hf1]; simp [lam₁]
    rw [hexp, _root_.zpow_neg, zpow_one] at hb
    simpa using hb
  have hsq : (modularHalfChar ℚ_[2] 2 lam₁.val : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [modularHalfChar_sq_eq_borelModularCharWeight, borelModularCharWeight_apply,
      twoRhoPairing_eq_sum_lt, _root_.Padic.natCard_residueField]
    have hf0 : Finset.univ.filter ((0 : Fin 2) < ·) = {1} := by decide
    have hf1 : Finset.univ.filter ((1 : Fin 2) < ·) = ∅ := by decide
    have hexp : ∑ i : Fin 2, ∑ j ∈ Finset.univ.filter (i < ·),
        (Multiplicative.toAdd lam₁.val i - Multiplicative.toAdd lam₁.val j) = 1 := by
      rw [Fin.sum_univ_two, hf0, hf1]; simp [lam₁]
    rw [hexp, _root_.zpow_neg, zpow_one]
    norm_num
  exact ⟨hdisj, hint1, hint2, htr, hmod, hsq⟩

end CartanIwasawaWitness

end PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke
