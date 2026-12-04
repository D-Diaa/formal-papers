/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.CategoryTheory.Abelian.Exact
public import TauCeti.AlgebraicGeometry.Modules.SymmetricPower.Sections
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.SymmetricPower.Sections
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections
public import TauCeti.AlgebraicGeometry.VectorBundle.SymmetricPower.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Images
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.BundleExactness

/-!
# Symmetric Algebra Splitting and Rank-One Subbundle Exact Sequence

This module develops the basis-free polynomial identification
`SymmetricAlgebra R (M × R) ≃ₐ[R] Polynomial (SymmetricAlgebra R M)`, affine section compatibility
for `Scheme.Modules.symmetricPowerSectionsIso`, rank-one symmetric power multiplication
isomorphisms, and the short exact sequence for a rank-one subbundle.

## Main Results

* `AlgebraicGeometry.symProdSelfEquiv`, `AlgebraicGeometry.polyHomogSubmodule`,
  `AlgebraicGeometry.symSelfLinearEquiv`: basis-free polynomial model for `Sym^n (M × R)` and
  `Sym^n R`.
* `AlgebraicGeometry.symmetricPowerSectionsIso_mul`,
  `AlgebraicGeometry.symmetricPowerSectionsIso_one_comp_oneIso`,
  `AlgebraicGeometry.symmetricPowerSectionsIso_zero_comp_zeroIso`: compatibility of
  `Scheme.Modules.symmetricPowerSectionsIso` with multiplication and low-degree identifications.
* `AlgebraicGeometry.isIso_symmetricPowerMul_of_rank_one`,
  `AlgebraicGeometry.symmetricPowerMulIsoOfRankOne`,
  `AlgebraicGeometry.symmetricPowerSuccIsoOfRankOne`: rank-one symmetric power multiplication
  isomorphisms.
* `AlgebraicGeometry.shortExact_symmetricPower_of_invertible_sub`: for a short exact sequence
  `0 → L → E → Q → 0` with `L` of rank `1`, the sequence
  `0 → Sym^b E ⊗ L → Sym^{b+1} E → Sym^{b+1} Q → 0` is short exact.
* `AlgebraicGeometry.zero_of_forall_sectionsFunctor`: affine-local vanishing of quasi-coherent
  morphisms.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra

universe u

noncomputable section

namespace AlgebraicGeometry

/-! ### Section 1: Symmetric Algebra of `M × R` as `Polynomial (SymmetricAlgebra R M)` -/

section SymProdSelf

variable (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M]

/-- The `R`-algebra equivalence `SymmetricAlgebra R (M × R) ≃ₐ[R] Polynomial (SymmetricAlgebra R M)`
sending `ι (m, r)` to `C (ι m) + r • X`. -/
def symProdSelfEquiv :
    SymmetricAlgebra R (M × R) ≃ₐ[R] Polynomial (SymmetricAlgebra R M) :=
  AlgEquiv.ofAlgHom
    (SymmetricAlgebra.lift
      ((Polynomial.CAlgHom.toLinearMap.comp
          ((SymmetricAlgebra.ι R M).comp (LinearMap.fst R M R))) +
        ((LinearMap.toSpanSingleton R (Polynomial (SymmetricAlgebra R M)) Polynomial.X).comp
          (LinearMap.snd R M R))))
    (Polynomial.eval₂AlgHom (SymmetricAlgebra.map R (LinearMap.inl R M R))
      (SymmetricAlgebra.ι R (M × R) (0, 1)) (fun _ ↦ Commute.all _ _))
    (by
      apply Polynomial.algHom_ext'
      · apply SymmetricAlgebra.algHom_ext
        ext m
        simp [Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_C]
      · simp [Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_X])
    (by
      apply SymmetricAlgebra.algHom_ext
      ext x
      · simp [Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_C]
      · simp [Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_X, Algebra.smul_def])

/-- On generators, `symProdSelfEquiv` sends `ι (m, r)` to `C (ι m) + r • X`. -/
@[simp]
lemma symProdSelfEquiv_ι (m : M) (r : R) :
    symProdSelfEquiv R M (SymmetricAlgebra.ι R (M × R) (m, r)) =
      Polynomial.C (SymmetricAlgebra.ι R M m) + r • Polynomial.X := by
  simp [symProdSelfEquiv]

/-- Under `symProdSelfEquiv`, the map induced by `LinearMap.inl` becomes `Polynomial.C`. -/
@[simp]
lemma symProdSelfEquiv_map_inl (a : SymmetricAlgebra R M) :
    symProdSelfEquiv R M (SymmetricAlgebra.map R (LinearMap.inl R M R) a) = Polynomial.C a := by
  have h : (symProdSelfEquiv R M).toAlgHom.comp
      (SymmetricAlgebra.map R (LinearMap.inl R M R)) = Polynomial.CAlgHom := by
    apply SymmetricAlgebra.algHom_ext
    ext m
    simp [symProdSelfEquiv_ι]
  exact AlgHom.congr_fun h a

/-- The inverse of `symProdSelfEquiv` maps `Polynomial.C a` to `SymmetricAlgebra.map inl a`. -/
@[simp]
lemma symProdSelfEquiv_symm_C (a : SymmetricAlgebra R M) :
    (symProdSelfEquiv R M).symm (Polynomial.C a) =
      SymmetricAlgebra.map R (LinearMap.inl R M R) a := by
  apply (symProdSelfEquiv R M).injective
  rw [AlgEquiv.apply_symm_apply, symProdSelfEquiv_map_inl]

/-- The inverse of `symProdSelfEquiv` maps `Polynomial.X` to `ι (0, 1)`. -/
@[simp]
lemma symProdSelfEquiv_symm_X :
    (symProdSelfEquiv R M).symm Polynomial.X = SymmetricAlgebra.ι R (M × R) (0, 1) := by
  apply (symProdSelfEquiv R M).injective
  rw [AlgEquiv.apply_symm_apply, symProdSelfEquiv_ι]
  simp

/-- Under `symProdSelfEquiv`, `ι (0, r)` maps to `r • X`. -/
lemma symProdSelfEquiv_ι_inr (r : R) :
    symProdSelfEquiv R M (SymmetricAlgebra.ι R (M × R) (0, r)) = r • Polynomial.X := by
  rw [symProdSelfEquiv_ι]
  simp

/-- The degree-`n` homogeneous submodule of `Polynomial (SymmetricAlgebra R M)` with `X` in degree
`1` and `Sym^d M` in degree `d`. -/
def polyHomogSubmodule (n : ℕ) : Submodule R (Polynomial (SymmetricAlgebra R M)) where
  carrier := {P | (∀ k ≤ n, P.coeff k ∈ homogeneousSubmodule R M (n - k)) ∧
    (∀ k, n < k → P.coeff k = 0)}
  add_mem' {P Q} hP hQ := by
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · rw [Polynomial.coeff_add]
      exact Submodule.add_mem _ (hP.1 k hk) (hQ.1 k hk)
    · rw [Polynomial.coeff_add, hP.2 k hk, hQ.2 k hk, add_zero]
  zero_mem' := ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  smul_mem' r {P} hP := by
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · rw [AddMonoidAlgebra.coeff_smul_apply]
      exact Submodule.smul_mem _ r (hP.1 k hk)
    · rw [AddMonoidAlgebra.coeff_smul_apply, hP.2 k hk, smul_zero]

/-- Membership criterion for `polyHomogSubmodule`. -/
lemma mem_polyHomogSubmodule_iff {n : ℕ} {P : Polynomial (SymmetricAlgebra R M)} :
    P ∈ polyHomogSubmodule R M n ↔
      (∀ k ≤ n, P.coeff k ∈ homogeneousSubmodule R M (n - k)) ∧
        (∀ k, n < k → P.coeff k = 0) :=
  Iff.rfl

/-- Coefficient membership for elements of `polyHomogSubmodule`. -/
lemma polyHomogSubmodule_coeff_mem {n : ℕ} {P : Polynomial (SymmetricAlgebra R M)}
    (hP : P ∈ polyHomogSubmodule R M n) {k : ℕ} (hk : k ≤ n) :
    P.coeff k ∈ homogeneousSubmodule R M (n - k) :=
  ((mem_polyHomogSubmodule_iff R M).mp hP).1 k hk

/-- High-degree coefficient vanishing for elements of `polyHomogSubmodule`. -/
lemma polyHomogSubmodule_coeff_eq_zero {n : ℕ} {P : Polynomial (SymmetricAlgebra R M)}
    (hP : P ∈ polyHomogSubmodule R M n) {k : ℕ} (hk : n < k) :
    P.coeff k = 0 :=
  ((mem_polyHomogSubmodule_iff R M).mp hP).2 k hk

/-- Any polynomial whose coefficients above `m` vanish equals the finite sum of its first `m + 1`
terms. -/
lemma poly_eq_sum_range_of_coeff_zero {A : Type u} [Semiring A] (m : ℕ) (P : Polynomial A)
    (hP : ∀ k, m < k → P.coeff k = 0) :
    P = ∑ k ∈ Finset.range (m + 1), Polynomial.C (P.coeff k) * Polynomial.X ^ k := by
  ext d
  conv_rhs => rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  by_cases hd : d ≤ m
  · rw [Finset.sum_eq_single d]
    · simp
    · intro k _ hkd
      simp [hkd.symm]
    · intro hd'
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hd)) hd'
  · rw [hP d (Nat.lt_of_not_ge hd)]
    symm
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkd : d ≠ k := by
      have := Finset.mem_range.mp hk
      omega
    simp [hkd]

private lemma polyHomogSubmodule_one_mem :
    (1 : Polynomial (SymmetricAlgebra R M)) ∈ polyHomogSubmodule R M 0 := by
  rw [mem_polyHomogSubmodule_iff]
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    simp
  · simp [Polynomial.coeff_one, Nat.ne_of_gt hk]

private lemma polyHomogSubmodule_mul_mem {i j : ℕ} {P Q : Polynomial (SymmetricAlgebra R M)}
    (hP : P ∈ polyHomogSubmodule R M i) (hQ : Q ∈ polyHomogSubmodule R M j) :
    P * Q ∈ polyHomogSubmodule R M (i + j) := by
  rw [mem_polyHomogSubmodule_iff]
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · rw [Polynomial.coeff_mul]
    refine Submodule.sum_mem _ fun ab hab ↦ ?_
    rw [Finset.mem_antidiagonal] at hab
    by_cases ha : ab.1 ≤ i
    · by_cases hb : ab.2 ≤ j
      · have hdeg : (i - ab.1) + (j - ab.2) = i + j - k := by omega
        rw [← hdeg]
        exact SetLike.mul_mem_graded
          (polyHomogSubmodule_coeff_mem R M hP ha)
          (polyHomogSubmodule_coeff_mem R M hQ hb)
      · rw [polyHomogSubmodule_coeff_eq_zero R M hQ (Nat.lt_of_not_ge hb), mul_zero]
        exact Submodule.zero_mem _
    · rw [polyHomogSubmodule_coeff_eq_zero R M hP (Nat.lt_of_not_ge ha), zero_mul]
      exact Submodule.zero_mem _
  · rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    rw [Finset.mem_antidiagonal] at hab
    by_cases ha : i < ab.1
    · rw [polyHomogSubmodule_coeff_eq_zero R M hP ha, zero_mul]
    · rw [polyHomogSubmodule_coeff_eq_zero R M hQ (by omega), mul_zero]

private lemma symProdSelfEquiv_mem_polyHomogSubmodule {n : ℕ} {x : SymmetricAlgebra R (M × R)}
    (hx : x ∈ homogeneousSubmodule R (M × R) n) :
    symProdSelfEquiv R M x ∈ polyHomogSubmodule R M n := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (polyHomogSubmodule_one_mem R M)
  | add x y hx hy _ ihx ihy =>
    rw [map_add]
    exact Submodule.add_mem _ ihx ihy
  | mem_mul a ha m b hb ihb =>
    obtain ⟨⟨m₀, r₀⟩, rfl⟩ := ha
    rw [map_mul, symProdSelfEquiv_ι]
    have hgen : Polynomial.C (SymmetricAlgebra.ι R M m₀) + r₀ • Polynomial.X ∈
        polyHomogSubmodule R M 1 := by
      rw [mem_polyHomogSubmodule_iff]
      refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
      · cases k with
        | zero =>
          simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero,
            AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_zero, smul_zero, add_zero,
            Nat.sub_zero]
          exact ι_mem_homogeneousSubmodule R M m₀
        | succ k' =>
          have hk' : k' = 0 := by omega
          subst hk'
          simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ,
            AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_one, zero_add, Nat.sub_self]
          exact Submodule.smul_mem _ r₀ (SetLike.one_mem_graded (homogeneousSubmodule R M))
      · cases k with
        | zero => omega
        | succ k' =>
          have hk' : k' ≠ 0 := by omega
          simp [Polynomial.coeff_C_succ, Polynomial.coeff_X, hk']
    have hmul := polyHomogSubmodule_mul_mem R M hgen ihb
    rwa [add_comm 1 m] at hmul

/-- An element of `SymmetricAlgebra R (M × R)` is homogeneous of degree `n` if and only if its
image under `symProdSelfEquiv` lies in `polyHomogSubmodule R M n`. -/
lemma symProdSelf_mem_homogeneousSubmodule_iff (n : ℕ) (x : SymmetricAlgebra R (M × R)) :
    x ∈ homogeneousSubmodule R (M × R) n ↔
      symProdSelfEquiv R M x ∈ polyHomogSubmodule R M n := by
  constructor
  · exact symProdSelfEquiv_mem_polyHomogSubmodule R M
  · intro hP
    let P := symProdSelfEquiv R M x
    have hPsum : P = ∑ k ∈ Finset.range (n + 1), Polynomial.C (P.coeff k) * Polynomial.X ^ k :=
      poly_eq_sum_range_of_coeff_zero n P fun k hk ↦ polyHomogSubmodule_coeff_eq_zero R M hP hk
    have hx_eq : x = ∑ k ∈ Finset.range (n + 1),
        SymmetricAlgebra.map R (LinearMap.inl R M R) (P.coeff k) *
          (SymmetricAlgebra.ι R (M × R) (0, 1)) ^ k := by
      calc
        x = (symProdSelfEquiv R M).symm P := ((symProdSelfEquiv R M).symm_apply_apply x).symm
        _ = (symProdSelfEquiv R M).symm
              (∑ k ∈ Finset.range (n + 1), Polynomial.C (P.coeff k) * Polynomial.X ^ k) :=
            congrArg (symProdSelfEquiv R M).symm hPsum
        _ = ∑ k ∈ Finset.range (n + 1),
              (symProdSelfEquiv R M).symm (Polynomial.C (P.coeff k) * Polynomial.X ^ k) :=
            map_sum _ _ _
        _ = ∑ k ∈ Finset.range (n + 1),
              SymmetricAlgebra.map R (LinearMap.inl R M R) (P.coeff k) *
                (SymmetricAlgebra.ι R (M × R) (0, 1)) ^ k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [map_mul, map_pow, symProdSelfEquiv_symm_C, symProdSelfEquiv_symm_X]
    rw [hx_eq]
    refine Submodule.sum_mem _ fun k hk ↦ ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hleft : SymmetricAlgebra.map R (LinearMap.inl R M R) (P.coeff k) ∈
        homogeneousSubmodule R (M × R) (n - k) :=
      map_mem_homogeneousSubmodule (LinearMap.inl R M R) (polyHomogSubmodule_coeff_mem R M hP hk')
    have hright : (SymmetricAlgebra.ι R (M × R) (0, 1)) ^ k ∈
        homogeneousSubmodule R (M × R) k := by
      simpa using SetLike.pow_mem_graded k (ι_mem_homogeneousSubmodule R (M × R) (0, 1))
    have hdeg : (n - k) + k = n := Nat.sub_add_cancel hk'
    rw [← hdeg]
    exact SetLike.mul_mem_graded hleft hright

/-- Projecting `M × R → M` on `SymmetricAlgebra` extracts the constant term under
`symProdSelfEquiv`. -/
lemma symProdSelf_map_fst_symm (P : Polynomial (SymmetricAlgebra R M)) :
    SymmetricAlgebra.map R (LinearMap.fst R M R) ((symProdSelfEquiv R M).symm P) = P.coeff 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, Polynomial.coeff_add]
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, symProdSelfEquiv_symm_C,
      symProdSelfEquiv_symm_X, map_mul, map_pow]
    have hfst_inl : SymmetricAlgebra.map R (LinearMap.fst R M R)
        (SymmetricAlgebra.map R (LinearMap.inl R M R) a) = a := by
      rw [← AlgHom.comp_apply, SymmetricAlgebra.map_comp_map, LinearMap.fst_comp_inl,
        SymmetricAlgebra.map_id, AlgHom.id_apply]
    rw [hfst_inl, SymmetricAlgebra.map_apply_ι, LinearMap.fst_apply, map_zero]
    cases k with
    | zero => simp
    | succ k' => simp [zero_pow (Nat.succ_ne_zero k')]

private lemma map_zero_of_mem_homogeneous_pos {N : Type u} [AddCommGroup N] [Module R N]
    {m : ℕ} (hm : 0 < m) {a : SymmetricAlgebra R M} (ha : a ∈ homogeneousSubmodule R M m) :
    SymmetricAlgebra.map R (0 : M →ₗ[R] N) a = 0 := by
  revert hm
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap _ => intro hm; exact absurd hm (lt_irrefl 0)
  | add x y _ _ _ ihx ihy => intro hm; rw [map_add, ihx hm, ihy hm, add_zero]
  | mem_mul u hu _ _ _ _ =>
    intro _
    obtain ⟨v, rfl⟩ := hu
    rw [map_mul, SymmetricAlgebra.map_apply_ι, LinearMap.zero_apply, map_zero, zero_mul]

/-- Projecting `M × R → R` on a degree-`n` element of `SymmetricAlgebra R (M × R)` extracts the
top `X^n`-coefficient (in `Sym^0 M ≃ R`) times `(ι 1)^n`. -/
lemma symProdSelf_map_snd_of_mem {n : ℕ} {x : SymmetricAlgebra R (M × R)}
    (hx : x ∈ homogeneousSubmodule R (M × R) n) :
    SymmetricAlgebra.map R (LinearMap.snd R M R) x =
      (homogeneousSubmoduleZeroEquiv R M
        ⟨(symProdSelfEquiv R M x).coeff n, by
          have h := polyHomogSubmodule_coeff_mem R M
            ((symProdSelf_mem_homogeneousSubmodule_iff R M n x).mp hx) le_rfl
          simpa using h⟩) • (SymmetricAlgebra.ι R R (1 : R)) ^ n := by
  let P := symProdSelfEquiv R M x
  have hP := (symProdSelf_mem_homogeneousSubmodule_iff R M n x).mp hx
  have hPsum : P = ∑ k ∈ Finset.range (n + 1), Polynomial.C (P.coeff k) * Polynomial.X ^ k :=
    poly_eq_sum_range_of_coeff_zero n P fun k hk ↦ polyHomogSubmodule_coeff_eq_zero R M hP hk
  have hx_eq : x = ∑ k ∈ Finset.range (n + 1),
      SymmetricAlgebra.map R (LinearMap.inl R M R) (P.coeff k) *
        (SymmetricAlgebra.ι R (M × R) (0, 1)) ^ k := by
    calc
      x = (symProdSelfEquiv R M).symm P := ((symProdSelfEquiv R M).symm_apply_apply x).symm
      _ = (symProdSelfEquiv R M).symm
            (∑ k ∈ Finset.range (n + 1), Polynomial.C (P.coeff k) * Polynomial.X ^ k) :=
          congrArg (symProdSelfEquiv R M).symm hPsum
      _ = ∑ k ∈ Finset.range (n + 1),
            (symProdSelfEquiv R M).symm (Polynomial.C (P.coeff k) * Polynomial.X ^ k) :=
          map_sum _ _ _
      _ = ∑ k ∈ Finset.range (n + 1),
            SymmetricAlgebra.map R (LinearMap.inl R M R) (P.coeff k) *
              (SymmetricAlgebra.ι R (M × R) (0, 1)) ^ k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_mul, map_pow, symProdSelfEquiv_symm_C, symProdSelfEquiv_symm_X]
  conv_lhs => rw [hx_eq]
  rw [map_sum, Finset.sum_eq_single n]
  · rw [map_mul, map_pow, SymmetricAlgebra.map_apply_ι, LinearMap.snd_apply]
    have h0 : P.coeff n ∈ homogeneousSubmodule R M 0 := by
      simpa using polyHomogSubmodule_coeff_mem R M hP le_rfl
    have hc : P.coeff n = algebraMap R (SymmetricAlgebra R M)
        (homogeneousSubmoduleZeroEquiv R M ⟨P.coeff n, h0⟩) :=
      (algebraMap_homogeneousSubmoduleZeroEquiv_apply R M ⟨P.coeff n, h0⟩).symm
    conv_lhs => rw [hc, AlgHom.commutes, AlgHom.commutes]
    rw [Algebra.smul_def]
  · intro k hk hkn
    have hkn' : k < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkn
    rw [map_mul, ← AlgHom.comp_apply, SymmetricAlgebra.map_comp_map, LinearMap.snd_comp_inl]
    have hzero := map_zero_of_mem_homogeneous_pos R M (N := R) (m := n - k) (by omega)
      (polyHomogSubmodule_coeff_mem R M hP (le_of_lt hkn'))
    rw [hzero, zero_mul]
  · intro hn
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn

/-- The `R`-algebra equivalence `SymmetricAlgebra R R ≃ₐ[R] Polynomial R`. -/
def symSelfAlgEquiv : SymmetricAlgebra R R ≃ₐ[R] Polynomial R :=
  AlgEquiv.ofAlgHom
    (SymmetricAlgebra.lift (LinearMap.toSpanSingleton R (Polynomial R) Polynomial.X))
    (Polynomial.aeval (SymmetricAlgebra.ι R R (1 : R)))
    (by
      apply Polynomial.algHom_ext
      simp)
    (by
      apply SymmetricAlgebra.algHom_ext
      ext
      simp)

/-- On generators, `symSelfAlgEquiv` sends `ι r` to `r • X`. -/
@[simp]
lemma symSelfAlgEquiv_ι (r : R) :
    symSelfAlgEquiv R (SymmetricAlgebra.ι R R r) = r • Polynomial.X := by
  simp [symSelfAlgEquiv]

/-- Characterization of degree-`n` homogeneous elements of `SymmetricAlgebra R R`. -/
lemma symSelf_mem_homogeneousSubmodule_iff (n : ℕ) (x : SymmetricAlgebra R R) :
    x ∈ homogeneousSubmodule R R n ↔
      ∃ r : R, x = r • (SymmetricAlgebra.ι R R (1 : R)) ^ n := by
  constructor
  · intro hx
    induction hx using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      exact ⟨r, by simp [Algebra.algebraMap_eq_smul_one]⟩
    | add x y _ _ _ ihx ihy =>
      obtain ⟨r, rfl⟩ := ihx
      obtain ⟨s, rfl⟩ := ihy
      exact ⟨r + s, (add_smul r s _).symm⟩
    | mem_mul a ha m b _ ihb =>
      obtain ⟨r, rfl⟩ := ha
      obtain ⟨s, rfl⟩ := ihb
      refine ⟨r * s, ?_⟩
      have hr : SymmetricAlgebra.ι R R r = r • SymmetricAlgebra.ι R R (1 : R) := by
        rw [← map_smul, smul_eq_mul, mul_one]
      rw [hr, smul_mul_smul_comm, pow_succ', mul_comm (SymmetricAlgebra.ι R R 1)]
  · rintro ⟨r, rfl⟩
    have hpow : (SymmetricAlgebra.ι R R (1 : R)) ^ n ∈ homogeneousSubmodule R R n := by
      simpa using SetLike.pow_mem_graded n (ι_mem_homogeneousSubmodule R R (1 : R))
    exact Submodule.smul_mem _ r hpow

/-- The `R`-linear equivalence `Sym^n R ≃ₗ[R] R` sending `r • (ι 1)^n` to `r`. -/
def symSelfLinearEquiv (n : ℕ) :
    homogeneousSubmodule R R n ≃ₗ[R] R where
  toFun x := (symSelfAlgEquiv R x.1).coeff n
  map_add' x y := by simp
  map_smul' r x := by simp
  invFun r := ⟨r • (SymmetricAlgebra.ι R R (1 : R)) ^ n,
    (symSelf_mem_homogeneousSubmodule_iff R n _).mpr ⟨r, rfl⟩⟩
  left_inv x := by
    apply Subtype.ext
    obtain ⟨r, hr⟩ := (symSelf_mem_homogeneousSubmodule_iff R n x.1).mp x.2
    have hcoeff : (symSelfAlgEquiv R x.1).coeff n = r := by
      rw [hr, map_smul, map_pow, symSelfAlgEquiv_ι, one_smul, AddMonoidAlgebra.coeff_smul_apply,
        Polynomial.coeff_X_pow_self, smul_eq_mul, mul_one]
    change ((symSelfAlgEquiv R x.1).coeff n) • (SymmetricAlgebra.ι R R (1 : R)) ^ n = x.1
    rw [hcoeff, hr]
  right_inv r := by
    change (symSelfAlgEquiv R (r • (SymmetricAlgebra.ι R R (1 : R)) ^ n)).coeff n = r
    rw [map_smul, map_pow, symSelfAlgEquiv_ι, one_smul, AddMonoidAlgebra.coeff_smul_apply,
      Polynomial.coeff_X_pow_self, smul_eq_mul, mul_one]

/-- Evaluation formula for `symSelfLinearEquiv`. -/
@[simp]
lemma symSelfLinearEquiv_apply (n : ℕ) (x : homogeneousSubmodule R R n) :
    symSelfLinearEquiv R n x = (symSelfAlgEquiv R x.1).coeff n := by
  unfold symSelfLinearEquiv
  rfl

/-- Symmetric power multiplication `Sym^a R ⊗ Sym^b R ⟶ Sym^{a+b} R` is an isomorphism. -/
lemma isIso_moduleSymMul_self (a b : ℕ) :
    IsIso (ModuleCat.symmetricPower.mul (ModuleCat.of R R) a b) := by
  let ea : (ModuleCat.of R R).symmetricPower a ≅ ModuleCat.of R R :=
    (symSelfLinearEquiv R a).toModuleIso
  let eb : (ModuleCat.of R R).symmetricPower b ≅ ModuleCat.of R R :=
    (symSelfLinearEquiv R b).toModuleIso
  let eab : (ModuleCat.of R R).symmetricPower (a + b) ≅ ModuleCat.of R R :=
    (symSelfLinearEquiv R (a + b)).toModuleIso
  have hcomm : ModuleCat.symmetricPower.mul (ModuleCat.of R R) a b ≫ eab.hom =
      (ea.hom ⊗ₘ eb.hom) ≫ (λ_ (ModuleCat.of R R)).hom := by
    refine ModuleCat.MonoidalCategory.tensor_ext fun x y ↦ ?_
    obtain ⟨r, hr⟩ := (symSelf_mem_homogeneousSubmodule_iff R a x.1).mp x.2
    obtain ⟨s, hs⟩ := (symSelf_mem_homogeneousSubmodule_iff R b y.1).mp y.2
    have hrx : ea.hom x = r := by
      change (symSelfAlgEquiv R x.1).coeff a = r
      rw [hr, map_smul, map_pow, symSelfAlgEquiv_ι, one_smul, AddMonoidAlgebra.coeff_smul_apply,
        Polynomial.coeff_X_pow_self, smul_eq_mul, mul_one]
    have hsy : eb.hom y = s := by
      change (symSelfAlgEquiv R y.1).coeff b = s
      rw [hs, map_smul, map_pow, symSelfAlgEquiv_ι, one_smul, AddMonoidAlgebra.coeff_smul_apply,
        Polynomial.coeff_X_pow_self, smul_eq_mul, mul_one]
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
      hrx, hsy, ModuleCat.MonoidalCategory.leftUnitor_hom_apply, smul_eq_mul]
    change (symSelfAlgEquiv R
      (ModuleCat.symmetricPower.mul (ModuleCat.of R R) a b (x ⊗ₜ[R] y)).1).coeff (a + b) = r * s
    rw [ModuleCat.symmetricPower.coe_mul_tmul, hr, hs, smul_mul_smul_comm, ← pow_add, map_smul,
      map_pow, symSelfAlgEquiv_ι, one_smul, AddMonoidAlgebra.coeff_smul_apply,
      Polynomial.coeff_X_pow_self, smul_eq_mul, mul_one]
  have hcomp : IsIso (ModuleCat.symmetricPower.mul (ModuleCat.of R R) a b ≫ eab.hom) := by
    rw [hcomm]
    infer_instance
  exact IsIso.of_isIso_comp_right (ModuleCat.symmetricPower.mul (ModuleCat.of R R) a b) eab.hom

end SymProdSelf

/-! ### Section 2: Site-Level and Affine Sections Compatibility -/

section SiteCompat

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {R : Sheaf J CommRingCat.{u}}

private theorem unit_comp_val_symmetricPowerOneIso_hom_app
    (M : _root_.SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)) :
    (PresheafOfModules.sheafificationAdjunction
        (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).unit.app
        ((PresheafOfModulesOfCommRing.symmetricPower (R := R.obj) 1).obj M.val) ≫
      ((_root_.SheafOfModules.symmetricPowerIso 1 M).inv ≫
        (_root_.SheafOfModules.symmetricPowerOneIso R).hom.app M).val =
    (PresheafOfModulesOfCommRing.symmetricPowerOneIso R.obj).hom.app M.val := by
  have e : (_root_.SheafOfModules.symmetricPowerIso 1 M).inv ≫
        (_root_.SheafOfModules.symmetricPowerOneIso R).hom.app M =
      (PresheafOfModules.sheafification
          (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).map
          ((PresheafOfModulesOfCommRing.symmetricPowerOneIso R.obj).hom.app M.val) ≫
        (PresheafOfModules.sheafificationAdjunction
          (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).counit.app M := by
    rw [_root_.SheafOfModules.symmetricPowerOneIso_hom_app, Iso.inv_hom_id_assoc,
      TauCeti.SheafOfModules.sheafificationIso_hom]
  rw [e]
  exact ((PresheafOfModules.sheafificationAdjunction
    (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).unit.naturality_assoc _ _).symm.trans
      ((congrArg ((PresheafOfModulesOfCommRing.symmetricPowerOneIso R.obj).hom.app M.val ≫ ·)
        ((PresheafOfModules.sheafificationAdjunction
          (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).right_triangle_components M)).trans
        (Category.comp_id _))

private theorem unit_comp_val_symmetricPowerZeroIso_hom_app
    (M : _root_.SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)) :
    (PresheafOfModules.sheafificationAdjunction
        (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).unit.app
        ((PresheafOfModulesOfCommRing.symmetricPower (R := R.obj) 0).obj M.val) ≫
      ((_root_.SheafOfModules.symmetricPowerIso 0 M).inv ≫
        (_root_.SheafOfModules.symmetricPowerZeroIso R).hom.app M).val =
    (PresheafOfModulesOfCommRing.symmetricPowerZeroIso R.obj).hom.app M.val := by
  have e : (_root_.SheafOfModules.symmetricPowerIso 0 M).inv ≫
        (_root_.SheafOfModules.symmetricPowerZeroIso R).hom.app M =
      (PresheafOfModules.sheafification
          (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).map
          ((PresheafOfModulesOfCommRing.symmetricPowerZeroIso R.obj).hom.app M.val) ≫
        (PresheafOfModules.sheafificationAdjunction
          (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).counit.app
          (_root_.SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)) := by
    rw [_root_.SheafOfModules.symmetricPowerZeroIso_hom_app, Iso.inv_hom_id_assoc,
      TauCeti.SheafOfModules.sheafificationIso_hom]
  rw [e]
  exact ((PresheafOfModules.sheafificationAdjunction
    (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).unit.naturality_assoc _ _).symm.trans
      ((congrArg ((PresheafOfModulesOfCommRing.symmetricPowerZeroIso R.obj).hom.app M.val ≫ ·)
        ((PresheafOfModules.sheafificationAdjunction
          (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).right_triangle_components
          (_root_.SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)))).trans
        (Category.comp_id _))

end SiteCompat

section SymmetricPowerSheaves

open AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

private abbrev symObj (M : X.Modules) (n : ℕ) : X.Modules :=
  (_root_.SheafOfModules.symmetricPower X.sheaf n).obj M

private abbrev symMap {M N : X.Modules} (φ : M ⟶ N) (n : ℕ) : symObj M n ⟶ symObj N n :=
  (_root_.SheafOfModules.symmetricPower X.sheaf n).map φ

private abbrev symMul (M : X.Modules) (i j : ℕ) : symObj M i ⊗ symObj M j ⟶ symObj M (i + j) :=
  _root_.SheafOfModules.symmetricPowerMul (R := X.sheaf) M i j

private def symSecIso (M : X.Modules) [M.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U)
    (n : ℕ) :
    ((sectionsFunctor U).obj M).symmetricPower n ≅ (sectionsFunctor U).obj (symObj M n) :=
  M.symmetricPowerSectionsIso hU n

/-- Quasi-coherence of `Sym^n E` for a finite locally free sheaf `E`. -/
lemma isQuasicoherent_symmetricPower_of_finiteLocallyFree (E : FiniteLocallyFreeSheaf X) (n : ℕ) :
    ((_root_.SheafOfModules.symmetricPower X.sheaf n).obj E.obj : X.Modules).IsQuasicoherent := by
  have h : ((FiniteLocallyFreeSheaf.symmetricPower X n).obj E).obj.IsQuasicoherent :=
    ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj
      ((FiniteLocallyFreeSheaf.symmetricPower X n).obj E)).property
  rwa [FiniteLocallyFreeSheaf.symmetricPower_obj_obj n E] at h

/-- Right whiskering in `X.Modules` preserves epimorphisms. -/
lemma epi_whiskerRight_modules {A B C : X.Modules} (f : A ⟶ B) [Epi f] :
    Epi (f ▷ C) :=
  Functor.map_epi (MonoidalCategory.tensorRight C) f

/-- Left whiskering in `X.Modules` preserves epimorphisms. -/
lemma epi_whiskerLeft_modules {A B C : X.Modules} (f : B ⟶ C) [Epi f] :
    Epi (A ◁ f) :=
  Functor.map_epi (MonoidalCategory.tensorLeft A) f

/-- On an affine open `U`, `symmetricPowerSectionsIso` intertwines sheaf-level symmetric power
multiplication with module-level `ModuleCat.symmetricPower.mul`. -/
@[reassoc]
theorem symmetricPowerSectionsIso_mul (M : X.Modules) [M.IsQuasicoherent] {U : X.Opens}
    (hU : IsAffineOpen U) (i j : ℕ) :
    ((M.symmetricPowerSectionsIso hU i).hom ⊗ₘ (M.symmetricPowerSectionsIso hU j).hom) ≫
        Functor.LaxMonoidal.μ (sectionsFunctor U) _ _ ≫
        (sectionsFunctor U).map (_root_.SheafOfModules.symmetricPowerMul (R := X.sheaf) M i j) =
      ModuleCat.symmetricPower.mul ((sectionsFunctor U).obj M) i j ≫
        (M.symmetricPowerSectionsIso hU (i + j)).hom := by
  refine ModuleCat.MonoidalCategory.tensor_ext fun x y ↦ ?_
  let F : QuasicoherentSheaf X := ⟨M, inferInstance⟩
  let A := ((gradedSymmetricAlgebra X).obj F).obj
  have hmul_alg : gradedSymmetricAlgebraSectionsEquiv F hU (x.1 * y.1) =
      gradedSymmetricAlgebraSectionsEquiv F hU x.1 *
        gradedSymmetricAlgebraSectionsEquiv F hU y.1 :=
    map_mul (gradedSymmetricAlgebraSectionsEquiv F hU) x.1 y.1
  let xy : ((sectionsFunctor U).obj M).symmetricPower (i + j) :=
    ModuleCat.symmetricPower.mul ((sectionsFunctor U).obj M) i j (x ⊗ₜ[Γ(X, U)] y)
  have hxy : xy.1 = x.1 * y.1 := ModuleCat.symmetricPower.coe_mul_tmul _ x y
  rw [← hxy, gradedSymmetricAlgebraSectionsEquiv_homogeneous F hU (i + j) xy,
    gradedSymmetricAlgebraSectionsEquiv_homogeneous F hU i x,
    gradedSymmetricAlgebraSectionsEquiv_homogeneous F hU j y] at hmul_alg
  have hmul_alg' := hmul_alg.trans (DirectSum.of_mul_of (A := fun n ↦ Γ(A.X n, U)) _ _)
  have hdeg := DirectSum.of_injective (i + j) hmul_alg'
  erw [CommMon.sections_gMul_def, mul_gradedSymmetricAlgebra] at hdeg
  have heq_cancel : ∀ (P Q : X.Modules) (hPQ : P = Q) (z : (sectionsFunctor U).obj P),
      (sectionsFunctor U).map (eqToHom hPQ.symm) ((sectionsFunctor U).map (eqToHom hPQ) z) = z := by
    rintro P _ rfl z
    rw [eqToHom_refl, CategoryTheory.Functor.map_id]
    rfl
  have hA : ∀ n : ℕ, (A.X n : X.Modules) = symObj M n := fun n ↦
    gradedSymmetricAlgebra_obj_obj_X F n
  have hL : (sectionsFunctor U).map (eqToHom (hA (i + j)))
      ((sectionsFunctor U).map (eqToHom (hA (i + j)).symm)
        ((symSecIso M hU (i + j)).hom xy)) =
      (symSecIso M hU (i + j)).hom xy :=
    heq_cancel _ _ _ _
  have hdeg' := congrArg ((sectionsFunctor U).map (eqToHom (hA (i + j)))) hdeg
  have hdeg'' := hL.symm.trans hdeg'
  let f1 : symObj M i ⊗ symObj M j ⟶ (A.X i : X.Modules) ⊗ (A.X j : X.Modules) :=
    eqToHom (hA i).symm ⊗ₘ eqToHom (hA j).symm
  let f2 : (A.X i : X.Modules) ⊗ (A.X j : X.Modules) ⟶ (A.X (i + j) : X.Modules) :=
    (eqToHom (by rw [hA i, hA j]) : (A.X i : X.Modules) ⊗ (A.X j : X.Modules) ⟶
        symObj M i ⊗ symObj M j) ≫
      symMul M i j ≫ eqToHom (hA (i + j)).symm
  let f3 : (A.X (i + j) : X.Modules) ⟶ symObj M (i + j) := eqToHom (hA (i + j))
  have hcomp_aux : ∀ {P Q R P' Q' R' : X.Modules} (hP : P = P') (hQ : Q = Q') (hR : R = R')
      (g : P' ⊗ Q' ⟶ R'),
      (eqToHom hP.symm ⊗ₘ eqToHom hQ.symm) ≫
        ((eqToHom (by rw [hP, hQ]) : P ⊗ Q ⟶ P' ⊗ Q') ≫ g ≫ eqToHom hR.symm) ≫
        eqToHom hR = g := by
    rintro P Q R _ _ _ rfl rfl rfl g
    simp
  have hcomp : f1 ≫ f2 ≫ f3 = symMul M i j :=
    hcomp_aux (hA i) (hA j) (hA (i + j)) (symMul M i j)
  have hμ := ConcreteCategory.congr_hom
    (Functor.LaxMonoidal.μ_natural (sectionsFunctor U)
      (eqToHom (hA i).symm) (eqToHom (hA j).symm))
    ((symSecIso M hU i).hom x ⊗ₜ[Γ(X, U)] (symSecIso M hU j).hom y)
  have hμ' : Functor.LaxMonoidal.μ (sectionsFunctor U) (A.X i : X.Modules) (A.X j : X.Modules)
      ((sectionsFunctor U).map (eqToHom (hA i).symm) ((symSecIso M hU i).hom x) ⊗ₜ[Γ(X, U)]
        (sectionsFunctor U).map (eqToHom (hA j).symm) ((symSecIso M hU j).hom y)) =
      (sectionsFunctor U).map f1
        (Functor.LaxMonoidal.μ (sectionsFunctor U) (symObj M i) (symObj M j)
          ((symSecIso M hU i).hom x ⊗ₜ[Γ(X, U)] (symSecIso M hU j).hom y)) := hμ
  have hR : (sectionsFunctor U).map f3
      ((sectionsFunctor U).map f2
        (Functor.LaxMonoidal.μ (sectionsFunctor U) (A.X i : X.Modules) (A.X j : X.Modules)
          ((sectionsFunctor U).map (eqToHom (hA i).symm) ((symSecIso M hU i).hom x) ⊗ₜ[Γ(X, U)]
            (sectionsFunctor U).map (eqToHom (hA j).symm) ((symSecIso M hU j).hom y)))) =
      (sectionsFunctor U).map (symMul M i j)
        (Functor.LaxMonoidal.μ (sectionsFunctor U) (symObj M i) (symObj M j)
          ((symSecIso M hU i).hom x ⊗ₜ[Γ(X, U)] (symSecIso M hU j).hom y)) := by
    rw [hμ']
    have hmap : (sectionsFunctor U).map f1 ≫ (sectionsFunctor U).map f2 ≫
        (sectionsFunctor U).map f3 = (sectionsFunctor U).map (symMul M i j) := by
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hcomp]
    exact ConcreteCategory.congr_hom hmap _
  exact (hdeg''.trans hR).symm

/-- On an affine open `U`, `symmetricPowerSectionsIso` at degree `1` agrees with
`SheafOfModules.symmetricPowerOneIso`. -/
@[reassoc]
theorem symmetricPowerSectionsIso_one_comp_oneIso (M : X.Modules) [M.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) :
    (M.symmetricPowerSectionsIso hU 1).hom ≫
        (sectionsFunctor U).map ((_root_.SheafOfModules.symmetricPowerOneIso X.sheaf).hom.app M) =
      (ModuleCat.symmetricPower.iso₁ ((sectionsFunctor U).obj M)).hom := by
  ext x
  rw [ModuleCat.comp_apply, M.symmetricPowerSectionsIso_hom_apply hU 1 x]
  have h := ConcreteCategory.congr_hom
    (congrArg (fun α ↦ α.app (op U))
      (unit_comp_val_symmetricPowerOneIso_hom_app (R := X.sheaf) M)) x
  have h1 := ConcreteCategory.congr_hom
    (PresheafOfModulesOfCommRing.symmetricPowerOneIso_hom_app_app (R := X.presheaf) M.val (op U)) x
  exact h.trans h1

/-- On an affine open `U`, `symmetricPowerSectionsIso` at degree `0` agrees with
`SheafOfModules.symmetricPowerZeroIso`. -/
@[reassoc]
theorem symmetricPowerSectionsIso_zero_comp_zeroIso (M : X.Modules) [M.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) :
    (M.symmetricPowerSectionsIso hU 0).hom ≫
        (sectionsFunctor U).map ((_root_.SheafOfModules.symmetricPowerZeroIso X.sheaf).hom.app M) =
      (ModuleCat.symmetricPower.iso₀ ((sectionsFunctor U).obj M)).hom := by
  ext x
  rw [ModuleCat.comp_apply, M.symmetricPowerSectionsIso_hom_apply hU 0 x]
  have h := ConcreteCategory.congr_hom
    (congrArg (fun α ↦ α.app (op U))
      (unit_comp_val_symmetricPowerZeroIso_hom_app (R := X.sheaf) M)) x
  have h0 := ConcreteCategory.congr_hom
    (PresheafOfModulesOfCommRing.symmetricPowerZeroIso_hom_app_app (R := X.presheaf) M.val (op U))
      x
  exact h.trans h0

/-! ### Section 3: Rank-One Symmetric Power Multiplication Isomorphisms -/

/-- For a rank-`1` finite locally free sheaf `L`, symmetric power multiplication
`Sym^a L ⊗ Sym^b L ⟶ Sym^{a+b} L` is an isomorphism. -/
theorem isIso_symmetricPowerMul_of_rank_one (L : FiniteLocallyFreeSheaf X)
    (hL : ∀ x : X, L.rank x = 1) (a b : ℕ) :
    IsIso (_root_.SheafOfModules.symmetricPowerMul (R := X.sheaf) L.obj a b) := by
  have : (symObj L.obj a).IsQuasicoherent :=
    isQuasicoherent_symmetricPower_of_finiteLocallyFree L a
  have : (symObj L.obj b).IsQuasicoherent :=
    isQuasicoherent_symmetricPower_of_finiteLocallyFree L b
  have : (symObj L.obj (a + b)).IsQuasicoherent :=
    isQuasicoherent_symmetricPower_of_finiteLocallyFree L (a + b)
  refine isIso_of_forall_sectionsFunctor _ fun x ↦ ?_
  obtain ⟨U, hxU, hU, ⟨eL⟩⟩ := exists_affineOpen_trivial_of_rank_one L hL x
  refine ⟨U, hxU, hU, ?_⟩
  have : IsIso (Functor.LaxMonoidal.μ (sectionsFunctor U) (symObj L.obj a) (symObj L.obj b)) :=
    isIso_sectionsFunctor_μ hU (symObj L.obj a) (symObj L.obj b)
  let R : Type u := Γ(X, U)
  let ML : ModuleCat.{u} R := (sectionsFunctor U).obj L.obj
  let eMod : ML ≅ ModuleCat.of R R := eL.toModuleIso
  have hmul_triv : IsIso (ModuleCat.symmetricPower.mul ML a b) := by
    have hnat := ModuleCat.symmetricPower.mul_naturality eMod.hom a b
    have hR : IsIso (ModuleCat.symmetricPower.mul (ModuleCat.of R R) a b) :=
      isIso_moduleSymMul_self R a b
    have hleft : IsIso ((ModuleCat.symmetricPower.map eMod.hom a ⊗ₘ
        ModuleCat.symmetricPower.map eMod.hom b) ≫
        ModuleCat.symmetricPower.mul (ModuleCat.of R R) a b) := by
      have : IsIso (ModuleCat.symmetricPower.map eMod.hom a) :=
        ((ModuleCat.symmetricPower.functor R a).mapIso eMod).isIso_hom
      have : IsIso (ModuleCat.symmetricPower.map eMod.hom b) :=
        ((ModuleCat.symmetricPower.functor R b).mapIso eMod).isIso_hom
      infer_instance
    rw [hnat] at hleft
    have : IsIso (ModuleCat.symmetricPower.map eMod.hom (a + b)) :=
      ((ModuleCat.symmetricPower.functor R (a + b)).mapIso eMod).isIso_hom
    exact IsIso.of_isIso_comp_right (ModuleCat.symmetricPower.mul ML a b)
      (ModuleCat.symmetricPower.map eMod.hom (a + b))
  have hsq : ((symSecIso L.obj hU a).hom ⊗ₘ (symSecIso L.obj hU b).hom) ≫
      Functor.LaxMonoidal.μ (sectionsFunctor U) (symObj L.obj a) (symObj L.obj b) ≫
      (sectionsFunctor U).map (symMul L.obj a b) =
      ModuleCat.symmetricPower.mul ((sectionsFunctor U).obj L.obj) a b ≫
        (symSecIso L.obj hU (a + b)).hom :=
    symmetricPowerSectionsIso_mul L.obj hU a b
  have hRHS : IsIso (ModuleCat.symmetricPower.mul ((sectionsFunctor U).obj L.obj) a b ≫
      (symSecIso L.obj hU (a + b)).hom) :=
    @IsIso.comp_isIso _ _ _ _ _ _ _ hmul_triv (symSecIso L.obj hU (a + b)).isIso_hom
  rw [← hsq, ← Category.assoc] at hRHS
  have : IsIso (((symSecIso L.obj hU a).hom ⊗ₘ (symSecIso L.obj hU b).hom) ≫
      Functor.LaxMonoidal.μ (sectionsFunctor U) (symObj L.obj a) (symObj L.obj b)) :=
    inferInstance
  have : IsIso ((((symSecIso L.obj hU a).hom ⊗ₘ (symSecIso L.obj hU b).hom) ≫
      Functor.LaxMonoidal.μ (sectionsFunctor U) (symObj L.obj a) (symObj L.obj b)) ≫
      (sectionsFunctor U).map (symMul L.obj a b)) := hRHS
  exact IsIso.of_isIso_comp_left
    (((symSecIso L.obj hU a).hom ⊗ₘ (symSecIso L.obj hU b).hom) ≫
      Functor.LaxMonoidal.μ (sectionsFunctor U) (symObj L.obj a) (symObj L.obj b))
    ((sectionsFunctor U).map (symMul L.obj a b))

/-- The multiplication isomorphism `Sym^a L ⊗ Sym^b L ≅ Sym^{a+b} L` for a rank-`1` bundle `L`. -/
def symmetricPowerMulIsoOfRankOne (L : FiniteLocallyFreeSheaf X)
    (hL : ∀ x : X, L.rank x = 1) (a b : ℕ) :
    (_root_.SheafOfModules.symmetricPower X.sheaf a).obj L.obj ⊗
      (_root_.SheafOfModules.symmetricPower X.sheaf b).obj L.obj ≅
      (_root_.SheafOfModules.symmetricPower X.sheaf (a + b)).obj L.obj :=
  @asIso _ _ _ _ (_root_.SheafOfModules.symmetricPowerMul (R := X.sheaf) L.obj a b)
    (isIso_symmetricPowerMul_of_rank_one L hL a b)

/-- The forward map of `symmetricPowerMulIsoOfRankOne` is symmetric power multiplication. -/
@[simp]
lemma symmetricPowerMulIsoOfRankOne_hom (L : FiniteLocallyFreeSheaf X)
    (hL : ∀ x : X, L.rank x = 1) (a b : ℕ) :
    (symmetricPowerMulIsoOfRankOne L hL a b).hom =
      _root_.SheafOfModules.symmetricPowerMul (R := X.sheaf) L.obj a b := by
  have := isIso_symmetricPowerMul_of_rank_one L hL a b
  exact asIso_hom _

/-- The step isomorphism `Sym^n L ⊗ L ≅ Sym^{n+1} L` for a rank-`1` bundle `L`. -/
def symmetricPowerSuccIsoOfRankOne (L : FiniteLocallyFreeSheaf X)
    (hL : ∀ x : X, L.rank x = 1) (n : ℕ) :
    (_root_.SheafOfModules.symmetricPower X.sheaf n).obj L.obj ⊗ L.obj ≅
      (_root_.SheafOfModules.symmetricPower X.sheaf (n + 1)).obj L.obj :=
  (Iso.refl _ ⊗ᵢ ((_root_.SheafOfModules.symmetricPowerOneIso X.sheaf).app L.obj).symm) ≪≫
    symmetricPowerMulIsoOfRankOne L hL n 1

/-- The forward map of `symmetricPowerSuccIsoOfRankOne`. -/
@[simp]
lemma symmetricPowerSuccIsoOfRankOne_hom (L : FiniteLocallyFreeSheaf X)
    (hL : ∀ x : X, L.rank x = 1) (n : ℕ) :
    (symmetricPowerSuccIsoOfRankOne L hL n).hom =
      (((_root_.SheafOfModules.symmetricPower X.sheaf n).obj L.obj : X.Modules) ◁
          (_root_.SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app L.obj) ≫
        _root_.SheafOfModules.symmetricPowerMul (R := X.sheaf) L.obj n 1 := by
  let oneL : symObj L.obj 1 ≅ L.obj :=
    (_root_.SheafOfModules.symmetricPowerOneIso X.sheaf).app L.obj
  change (Iso.refl (symObj L.obj n) ⊗ᵢ oneL.symm).hom ≫
      (symmetricPowerMulIsoOfRankOne L hL n 1).hom =
    (symObj L.obj n ◁ oneL.inv) ≫ symMul L.obj n 1
  rw [symmetricPowerMulIsoOfRankOne_hom, tensorIso_hom, Iso.refl_hom, Iso.symm_hom,
    MonoidalCategory.id_tensorHom]

/-! ### Section 4: Symmetric Power Short Exact Sequence for a Rank-One Subbundle -/

/-- Composition vanishes in the rank-one subbundle symmetric power sequence
`Sym^b E ⊗ L ⟶ Sym^{b+1} E ⟶ Sym^{b+1} Q`. -/
lemma symmetricPower_sub_comp_zero {L E Q : FiniteLocallyFreeSheaf X}
    {i : L.obj ⟶ E.obj} {p : E.obj ⟶ Q.obj} (hip : i ≫ p = 0) (b : ℕ) :
    ((𝟙 ((_root_.SheafOfModules.symmetricPower X.sheaf b).obj E.obj : X.Modules) ⊗ₘ
          (i ≫ (_root_.SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app E.obj)) ≫
        _root_.SheafOfModules.symmetricPowerMul (R := X.sheaf) E.obj b 1) ≫
      (_root_.SheafOfModules.symmetricPower X.sheaf (b + 1)).map p = 0 := by
  let oneE : symObj E.obj 1 ≅ E.obj :=
    (_root_.SheafOfModules.symmetricPowerOneIso X.sheaf).app E.obj
  let oneQ : symObj Q.obj 1 ≅ Q.obj :=
    (_root_.SheafOfModules.symmetricPowerOneIso X.sheaf).app Q.obj
  change ((𝟙 (symObj E.obj b) ⊗ₘ (i ≫ oneE.inv)) ≫ symMul E.obj b 1) ≫
    symMap p (b + 1) = 0
  have hnat : (symMap p b ⊗ₘ symMap p 1) ≫ symMul Q.obj b 1 =
      symMul E.obj b 1 ≫ symMap p (b + 1) :=
    _root_.SheafOfModules.symmetricPowerMul_naturality (R := X.sheaf) p b 1
  rw [Category.assoc, ← hnat]
  have h1nat : oneE.inv ≫ symMap p 1 = p ≫ oneQ.inv :=
    ((_root_.SheafOfModules.symmetricPowerOneIso X.sheaf).inv.naturality p).symm
  have h1 : (i ≫ oneE.inv) ≫ symMap p 1 = 0 := by
    rw [Category.assoc, h1nat, ← Category.assoc, hip, zero_comp]
  rw [← Category.assoc, tensorHom_comp_tensorHom, h1]
  have : MonoidalPreadditive X.Modules := TauCeti.monoidalPreadditive_of_isLeftAdjoint X.Modules
  simp

private lemma symSub_model_shortExact {R : Type u} [CommRing R] (MQ : ModuleCat.{u} R) (b : ℕ) :
    let MQR : ModuleCat.{u} R := ModuleCat.of R (MQ × R)
    let fModel : MQR.symmetricPower b ⟶ MQR.symmetricPower (b + 1) :=
      ModuleCat.ofHom
        { toFun := fun x ↦ ⟨x.1 * SymmetricAlgebra.ι R (MQ × R) (0, 1),
            SetLike.mul_mem_graded x.2 (ι_mem_homogeneousSubmodule R (MQ × R) (0, 1))⟩
          map_add' := fun x y ↦ Subtype.ext (add_mul x.1 y.1 _)
          map_smul' := fun r x ↦ Subtype.ext (smul_mul_assoc r x.1 _) }
    let gModel : MQR.symmetricPower (b + 1) ⟶ MQ.symmetricPower (b + 1) :=
      ModuleCat.symmetricPower.map (ModuleCat.ofHom (LinearMap.fst R MQ R)) (b + 1)
    ∃ hfg : fModel ≫ gModel = 0, (ShortComplex.mk fModel gModel hfg).ShortExact := by
  intro MQR fModel gModel
  have hfg : fModel ≫ gModel = 0 := by
    ext x
    rw [ModuleCat.comp_apply, ModuleCat.symmetricPower.coe_map_apply]
    change SymmetricAlgebra.map R (LinearMap.fst R MQ R)
        (x.1 * SymmetricAlgebra.ι R (MQ × R) (0, 1)) = 0
    rw [map_mul, SymmetricAlgebra.map_apply_ι, LinearMap.fst_apply, map_zero, mul_zero]
  refine ⟨hfg, ShortComplex.ShortExact.mk' ?_ ?_ ?_⟩
  · rw [ShortComplex.moduleCat_exact_iff]
    intro y hy
    have hy0 : (symProdSelfEquiv R MQ y.1).coeff 0 = 0 := by
      have h1 : SymmetricAlgebra.map R (LinearMap.fst R MQ R) y.1 = 0 := by
        have hval := congrArg Subtype.val hy
        rwa [ModuleCat.symmetricPower.coe_map_apply, Submodule.coe_zero] at hval
      rw [← (symProdSelfEquiv R MQ).symm_apply_apply y.1, symProdSelf_map_fst_symm] at h1
      exact h1
    let P := symProdSelfEquiv R MQ y.1
    have hP : P ∈ polyHomogSubmodule R MQ (b + 1) :=
      (symProdSelf_mem_homogeneousSubmodule_iff R MQ (b + 1) y.1).mp y.2
    have hdiv_mem : P.divX ∈ polyHomogSubmodule R MQ b := by
      rw [mem_polyHomogSubmodule_iff]
      refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
      · rw [Polynomial.coeff_divX]
        have h := polyHomogSubmodule_coeff_mem R MQ hP (Nat.succ_le_succ hk)
        simpa [Nat.succ_sub_succ_eq_sub] using h
      · rw [Polynomial.coeff_divX]
        exact polyHomogSubmodule_coeff_eq_zero R MQ hP (Nat.succ_lt_succ hk)
    let x0 : SymmetricAlgebra R (MQ × R) := (symProdSelfEquiv R MQ).symm P.divX
    have hx0 : x0 ∈ homogeneousSubmodule R (MQ × R) b :=
      (symProdSelf_mem_homogeneousSubmodule_iff R MQ b x0).mpr (by simpa [x0] using hdiv_mem)
    refine ⟨⟨x0, hx0⟩, Subtype.ext ?_⟩
    apply (symProdSelfEquiv R MQ).injective
    change symProdSelfEquiv R MQ (x0 * SymmetricAlgebra.ι R (MQ × R) (0, 1)) = P
    rw [map_mul, symProdSelfEquiv_ι_inr, one_smul]
    have hx0' : symProdSelfEquiv R MQ x0 = P.divX := (symProdSelfEquiv R MQ).apply_symm_apply _
    rw [hx0', mul_comm]
    have hdiv := Polynomial.X_mul_divX_add P
    rw [hy0, Polynomial.C_0, add_zero] at hdiv
    exact hdiv
  · rw [ModuleCat.mono_iff_injective]
    intro x₁ x₂ h
    apply Subtype.ext
    apply (symProdSelfEquiv R MQ).injective
    have h1 := congrArg (fun z : MQR.symmetricPower (b + 1) ↦ symProdSelfEquiv R MQ z.1) h
    change symProdSelfEquiv R MQ (x₁.1 * SymmetricAlgebra.ι R (MQ × R) (0, 1)) =
      symProdSelfEquiv R MQ (x₂.1 * SymmetricAlgebra.ι R (MQ × R) (0, 1)) at h1
    rw [map_mul, map_mul, symProdSelfEquiv_ι_inr, one_smul] at h1
    ext k
    have hk := congrArg (fun p : Polynomial (SymmetricAlgebra R MQ) ↦ p.coeff (k + 1)) h1
    simpa [Polynomial.coeff_mul_X] using hk
  · rw [ModuleCat.epi_iff_surjective]
    intro q
    let y0 : SymmetricAlgebra R (MQ × R) := (symProdSelfEquiv R MQ).symm (Polynomial.C q.1)
    have hy0 : y0 ∈ homogeneousSubmodule R (MQ × R) (b + 1) := by
      rw [symProdSelf_mem_homogeneousSubmodule_iff, AlgEquiv.apply_symm_apply,
        mem_polyHomogSubmodule_iff]
      refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
      · cases k with
        | zero => simp [q.2]
        | succ k' => simp [Polynomial.coeff_C_succ]
      · cases k with
        | zero => omega
        | succ k' => simp [Polynomial.coeff_C_succ]
    refine ⟨⟨y0, hy0⟩, Subtype.ext ?_⟩
    rw [ModuleCat.symmetricPower.coe_map_apply]
    exact (symProdSelf_map_fst_symm R MQ (Polynomial.C q.1)).trans (Polynomial.coeff_C_zero)

private lemma symSub_shortExact_on_affine
    {L E Q : FiniteLocallyFreeSheaf X}
    {i : L.obj ⟶ E.obj} {p : E.obj ⟶ Q.obj} {hip : i ≫ p = 0}
    (hS : (ShortComplex.mk i p hip).ShortExact) (b : ℕ)
    {U : X.Opens} (hU : IsAffineOpen U)
    (eL : (sectionsFunctor U).obj L.obj ≃ₗ[Γ(X, U)] Γ(X, U))
    {rQ : ℕ} (eQ : (sectionsFunctor U).obj Q.obj ≃ₗ[Γ(X, U)] (Fin rQ → Γ(X, U))) :
    ((ShortComplex.mk
      ((𝟙 (symObj E.obj b) ⊗ₘ
          (i ≫ (_root_.SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app E.obj)) ≫
        symMul E.obj b 1)
      (symMap p (b + 1))
      (symmetricPower_sub_comp_zero hip b)).map (sectionsFunctor U)).ShortExact := by
  let R : Type u := Γ(X, U)
  let ML : ModuleCat.{u} R := (sectionsFunctor U).obj L.obj
  let ME : ModuleCat.{u} R := (sectionsFunctor U).obj E.obj
  let MQ : ModuleCat.{u} R := (sectionsFunctor U).obj Q.obj
  let iU : ML ⟶ ME := (sectionsFunctor U).map i
  let pU : ME ⟶ MQ := (sectionsFunctor U).map p
  have hSU : ((ShortComplex.mk i p hip).map (sectionsFunctor U)).ShortExact :=
    shortExact_sectionsFunctor_of_shortExact hU hS
  have hsurj : Function.Surjective pU.hom := (ModuleCat.epi_iff_surjective _).mp hSU.epi_g
  let bQ : Module.Basis (Fin rQ) R MQ := (Pi.basisFun R (Fin rQ)).map eQ.symm
  have hs_ex : ∀ j : Fin rQ, ∃ v : ME, pU.hom v = bQ j := fun j ↦ hsurj (bQ j)
  choose v hv using hs_ex
  let sQ : MQ →ₗ[R] ME := bQ.constr R v
  have hsQ : ∀ q : MQ, pU.hom (sQ q) = q := by
    have hlin : pU.hom.comp sQ = LinearMap.id := bQ.ext fun j ↦ by simp [sQ, hv j]
    exact fun q ↦ LinearMap.congr_fun hlin q
  let eSplit0 : ME ≃ₗ[R] ML × MQ := splitLinearEquivOfSection hSU sQ hsQ
  let eSplit : ME ≃ₗ[R] MQ × R :=
    eSplit0 ≪≫ₗ LinearEquiv.prodComm R ML MQ ≪≫ₗ (LinearEquiv.refl R MQ).prodCongr eL
  have heSplit_iU : ∀ r : R, eSplit (iU (eL.symm r)) = (0, r) := fun r ↦ by
    have h0 : eSplit0 (iU (eL.symm r)) = (eL.symm r, 0) :=
      LinearMap.congr_fun (splitLinearEquivOfSection_comp_inl hSU sQ hsQ) (eL.symm r)
    change ((eSplit0 (iU (eL.symm r))).2, eL (eSplit0 (iU (eL.symm r))).1) = (0, r)
    rw [h0]
    exact Prod.ext rfl (eL.apply_symm_apply r)
  have hpU_split : pU.hom = (LinearMap.fst R MQ R).comp eSplit.toLinearMap := by
    ext x
    exact (splitLinearEquivOfSection_snd hSU sQ hsQ x).symm
  let eE : ME ≅ ModuleCat.of R (MQ × R) := eSplit.toModuleIso
  have : (symObj E.obj b).IsQuasicoherent :=
    isQuasicoherent_symmetricPower_of_finiteLocallyFree E b
  have : (symObj E.obj (b + 1)).IsQuasicoherent :=
    isQuasicoherent_symmetricPower_of_finiteLocallyFree E (b + 1)
  have : (symObj Q.obj (b + 1)).IsQuasicoherent :=
    isQuasicoherent_symmetricPower_of_finiteLocallyFree Q (b + 1)
  have : IsIso (Functor.LaxMonoidal.μ (sectionsFunctor U) (symObj E.obj b) L.obj) :=
    isIso_sectionsFunctor_μ hU (symObj E.obj b) L.obj
  have : IsIso (Functor.LaxMonoidal.μ (sectionsFunctor U) (symObj E.obj b) (symObj E.obj 1)) :=
    isIso_sectionsFunctor_μ hU (symObj E.obj b) (symObj E.obj 1)
  let MQR : ModuleCat.{u} R := ModuleCat.of R (MQ × R)
  let fModel : MQR.symmetricPower b ⟶ MQR.symmetricPower (b + 1) :=
    ModuleCat.ofHom
      { toFun := fun x ↦ ⟨x.1 * SymmetricAlgebra.ι R (MQ × R) (0, 1),
          SetLike.mul_mem_graded x.2 (ι_mem_homogeneousSubmodule R (MQ × R) (0, 1))⟩
        map_add' := fun x y ↦ Subtype.ext (add_mul x.1 y.1 _)
        map_smul' := fun r x ↦ Subtype.ext (smul_mul_assoc r x.1 _) }
  let gModel : MQR.symmetricPower (b + 1) ⟶ MQ.symmetricPower (b + 1) :=
    ModuleCat.symmetricPower.map (ModuleCat.ofHom (LinearMap.fst R MQ R)) (b + 1)
  obtain ⟨hfgModel, hModelSE⟩ := symSub_model_shortExact MQ b
  let e1 : MQR.symmetricPower b ≅ (sectionsFunctor U).obj (symObj E.obj b ⊗ L.obj) :=
    (ρ_ (MQR.symmetricPower b)).symm ≪≫
      (((ModuleCat.symmetricPower.functor R b).mapIso eE.symm ≪≫
          symSecIso E.obj hU b) ⊗ᵢ eL.symm.toModuleIso) ≪≫
      asIso (Functor.LaxMonoidal.μ (sectionsFunctor U) (symObj E.obj b) L.obj)
  let e2 : MQR.symmetricPower (b + 1) ≅ (sectionsFunctor U).obj (symObj E.obj (b + 1)) :=
    (ModuleCat.symmetricPower.functor R (b + 1)).mapIso eE.symm ≪≫
      symSecIso E.obj hU (b + 1)
  let e3 : MQ.symmetricPower (b + 1) ≅ (sectionsFunctor U).obj (symObj Q.obj (b + 1)) :=
    symSecIso Q.obj hU (b + 1)
  let oneIsoE : symObj E.obj 1 ≅ E.obj :=
    (_root_.SheafOfModules.symmetricPowerOneIso X.sheaf).app E.obj
  have h1 : (symSecIso E.obj hU 1).hom ≫
      (sectionsFunctor U).map oneIsoE.hom = (ModuleCat.symmetricPower.iso₁ ME).hom :=
    symmetricPowerSectionsIso_one_comp_oneIso E.obj hU
  have h1inv : (ModuleCat.symmetricPower.iso₁ ME).inv ≫
      (symSecIso E.obj hU 1).hom = (sectionsFunctor U).map oneIsoE.inv := by
    have : IsIso ((sectionsFunctor U).map oneIsoE.hom) :=
      ((sectionsFunctor U).mapIso oneIsoE).isIso_hom
    rw [← cancel_mono ((sectionsFunctor U).map oneIsoE.hom), Category.assoc, h1, Iso.inv_hom_id,
      ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  have hcomm1 : fModel ≫ e2.hom = e1.hom ≫
      (sectionsFunctor U).map
        ((𝟙 (symObj E.obj b) ⊗ₘ (i ≫ oneIsoE.inv)) ≫ symMul E.obj b 1) := by
    ext x
    have hLHS : (fModel ≫ e2.hom) x =
        (symSecIso E.obj hU (b + 1)).hom
          (ModuleCat.symmetricPower.map eE.symm.hom (b + 1) (fModel x)) := rfl
    rw [hLHS]
    let xE : ME.symmetricPower b := ModuleCat.symmetricPower.map eE.symm.hom b x
    have hRHS1 : e1.hom x =
        Functor.LaxMonoidal.μ (sectionsFunctor U) (symObj E.obj b) L.obj
          ((symSecIso E.obj hU b).hom xE ⊗ₜ[R] eL.symm 1) := rfl
    rw [ModuleCat.comp_apply, hRHS1, CategoryTheory.Functor.map_comp, ModuleCat.comp_apply]
    have hμ_nat := Functor.LaxMonoidal.μ_natural (sectionsFunctor U) (𝟙 (symObj E.obj b))
      (i ≫ oneIsoE.inv)
    have hnat_ap := ConcreteCategory.congr_hom hμ_nat
      ((symSecIso E.obj hU b).hom xE ⊗ₜ[R] eL.symm 1)
    simp only [ModuleCat.comp_apply, CategoryTheory.Functor.map_id] at hnat_ap
    rw [← hnat_ap]
    have h_i1 : (sectionsFunctor U).map (i ≫ oneIsoE.inv) (eL.symm 1) =
        (symSecIso E.obj hU 1).hom
          ((ModuleCat.symmetricPower.iso₁ ME).inv (eE.symm.hom (0, 1))) := by
      rw [CategoryTheory.Functor.map_comp, ModuleCat.comp_apply, ← h1inv, ModuleCat.comp_apply]
      congr 2
      apply eSplit.injective
      rw [heSplit_iU 1]
      exact (eSplit.apply_symm_apply (0, 1)).symm
    change _ = (sectionsFunctor U).map (symMul E.obj b 1)
      (Functor.LaxMonoidal.μ (sectionsFunctor U) (symObj E.obj b) (symObj E.obj 1)
        ((symSecIso E.obj hU b).hom xE ⊗ₜ[R]
          (sectionsFunctor U).map (i ≫ oneIsoE.inv) (eL.symm 1)))
    rw [h_i1]
    have hmul_eq : (((symSecIso E.obj hU b).hom ⊗ₘ (symSecIso E.obj hU 1).hom) ≫
        Functor.LaxMonoidal.μ (sectionsFunctor U) (symObj E.obj b) (symObj E.obj 1) ≫
        (sectionsFunctor U).map (symMul E.obj b 1)) =
        ModuleCat.symmetricPower.mul ME b 1 ≫ (symSecIso E.obj hU (b + 1)).hom :=
      symmetricPowerSectionsIso_mul E.obj hU b 1
    have hmul_ap := ConcreteCategory.congr_hom hmul_eq
      (xE ⊗ₜ[R] (ModuleCat.symmetricPower.iso₁ ME).inv (eE.symm.hom (0, 1)))
    have hmul_ap' : (sectionsFunctor U).map (symMul E.obj b 1)
        (Functor.LaxMonoidal.μ (sectionsFunctor U) (symObj E.obj b) (symObj E.obj 1)
          ((symSecIso E.obj hU b).hom xE ⊗ₜ[R]
            (symSecIso E.obj hU 1).hom
              ((ModuleCat.symmetricPower.iso₁ ME).inv (eE.symm.hom (0, 1))))) =
        (symSecIso E.obj hU (b + 1)).hom
          (ModuleCat.symmetricPower.mul ME b 1
            (xE ⊗ₜ[R] (ModuleCat.symmetricPower.iso₁ ME).inv (eE.symm.hom (0, 1)))) :=
      hmul_ap
    rw [hmul_ap']
    congr 1
    apply Subtype.ext
    rw [ModuleCat.symmetricPower.coe_map_apply, ModuleCat.symmetricPower.coe_mul_tmul,
      ModuleCat.symmetricPower.coe_map_apply, ModuleCat.symmetricPower.coe_iso₁_inv_apply]
    change SymmetricAlgebra.map R eE.symm.hom.hom (x.1 * SymmetricAlgebra.ι R (MQ × R) (0, 1)) =
      SymmetricAlgebra.map R eE.symm.hom.hom x.1 * SymmetricAlgebra.ι R ME (eE.symm.hom (0, 1))
    rw [map_mul, SymmetricAlgebra.map_apply_ι]
  have hcomm2 : gModel ≫ e3.hom = e2.hom ≫ (sectionsFunctor U).map (symMap p (b + 1)) := by
    have hnat : ModuleCat.symmetricPower.map pU (b + 1) ≫
        (symSecIso Q.obj hU (b + 1)).hom =
        (symSecIso E.obj hU (b + 1)).hom ≫
          (sectionsFunctor U).map (symMap p (b + 1)) :=
      E.obj.symmetricPowerSectionsIso_hom_naturality p hU (b + 1)
    have he2 : e2.hom = ModuleCat.symmetricPower.map eE.symm.hom (b + 1) ≫
        (symSecIso E.obj hU (b + 1)).hom := rfl
    rw [he2, Category.assoc, ← hnat, ← Category.assoc]
    congr 1
    ext x
    rw [ModuleCat.comp_apply, ModuleCat.symmetricPower.coe_map_apply,
      ModuleCat.symmetricPower.coe_map_apply, ModuleCat.symmetricPower.coe_map_apply,
      ← AlgHom.comp_apply, SymmetricAlgebra.map_comp_map]
    congr 2
    refine LinearMap.ext fun qr ↦ ?_
    have hp := LinearMap.congr_fun hpU_split (eSplit.symm qr)
    simpa [eE] using hp.symm
  let eSC : ShortComplex.mk fModel gModel hfgModel ≅
      ((ShortComplex.mk
        ((𝟙 (symObj E.obj b) ⊗ₘ (i ≫ oneIsoE.inv)) ≫ symMul E.obj b 1)
        (symMap p (b + 1))
        (symmetricPower_sub_comp_zero hip b)).map (sectionsFunctor U)) :=
    ShortComplex.isoMk e1 e2 e3 hcomm1.symm hcomm2.symm
  exact ShortComplex.shortExact_of_iso eSC hModelSE

/-- **Symmetric power short exact sequence for a rank-one subbundle.**
Given a short exact sequence `0 → L → E → Q → 0` of finite locally free sheaves on `X` with
`L.rank x = 1` everywhere, for every `b : ℕ` the sequence
`0 → Sym^b E ⊗ L → Sym^{b+1} E → Sym^{b+1} Q → 0` is short exact. -/
theorem shortExact_symmetricPower_of_invertible_sub
    {L E Q : FiniteLocallyFreeSheaf X} (hL : ∀ x : X, L.rank x = 1)
    {i : L.obj ⟶ E.obj} {p : E.obj ⟶ Q.obj} {hip : i ≫ p = 0}
    (hS : (ShortComplex.mk i p hip).ShortExact) (b : ℕ) :
    (ShortComplex.mk
      ((𝟙 ((_root_.SheafOfModules.symmetricPower X.sheaf b).obj E.obj : X.Modules) ⊗ₘ
          (i ≫ (_root_.SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app E.obj)) ≫
        _root_.SheafOfModules.symmetricPowerMul (R := X.sheaf) E.obj b 1)
      ((_root_.SheafOfModules.symmetricPower X.sheaf (b + 1)).map p)
      (symmetricPower_sub_comp_zero hip b)).ShortExact := by
  have : (symObj E.obj b).IsQuasicoherent :=
    isQuasicoherent_symmetricPower_of_finiteLocallyFree E b
  have : L.obj.IsQuasicoherent := ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj L).property
  have : (((_root_.SheafOfModules.symmetricPower X.sheaf b).obj E.obj : X.Modules) ⊗ L.obj
      ).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_tensorObj X (symObj E.obj b) L.obj
  have : (symObj E.obj (b + 1)).IsQuasicoherent :=
    isQuasicoherent_symmetricPower_of_finiteLocallyFree E (b + 1)
  have : (symObj Q.obj (b + 1)).IsQuasicoherent :=
    isQuasicoherent_symmetricPower_of_finiteLocallyFree Q (b + 1)
  refine shortExact_of_forall_sectionsFunctor fun x ↦ ?_
  obtain ⟨U, hxU, hU, ⟨bL⟩, ⟨bQ⟩⟩ := exists_affineOpen_basis_two L Q x
  let bL1 : Module.Basis (Fin 1) Γ(X, U) ((sectionsFunctor U).obj L.obj) :=
    bL.reindex (finCongr (hL x))
  let eL : (sectionsFunctor U).obj L.obj ≃ₗ[Γ(X, U)] Γ(X, U) :=
    bL1.equivFun ≪≫ₗ LinearEquiv.funUnique (Fin 1) Γ(X, U) Γ(X, U)
  exact ⟨U, hxU, hU, symSub_shortExact_on_affine hS b hU eL bQ.equivFun⟩

/-! ### Section 5: Kernel-Image Exactness and Affine-Local Vanishing -/

/-- The canonical short exact sequence `0 → ker f → A → im f → 0` in `X.Modules`. -/
lemma shortExact_kernel_factorThruImage {A B : X.Modules} (f : A ⟶ B) :
    (ShortComplex.mk (kernel.ι f) (Limits.factorThruImage f)
      ((cancel_mono (Limits.image.ι f)).mp (by simp))).ShortExact := by
  have hEx : (ShortComplex.mk (kernel.ι f) (Limits.factorThruImage f)
      ((cancel_mono (Limits.image.ι f)).mp (by simp))).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (ShortComplex.exact_kernel f).isColimitImage
  exact ShortComplex.ShortExact.mk' hEx inferInstance inferInstance

/-- The canonical short exact sequence `0 → im f → B → coker(im f → B) → 0` in `X.Modules`. -/
lemma shortExact_image_cokernel {A B : X.Modules} (f : A ⟶ B) :
    (ShortComplex.mk (Limits.image.ι f) (cokernel.π (Limits.image.ι f))
      (cokernel.condition _)).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _) inferInstance inferInstance

/-- A morphism of quasi-coherent `𝒪_X`-modules that vanishes on sections over an affine open
neighborhood of every point is zero. -/
theorem zero_of_forall_sectionsFunctor {A B : X.Modules}
    [A.IsQuasicoherent] [B.IsQuasicoherent] (α : A ⟶ B)
    (h : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (_ : IsAffineOpen U),
      (sectionsFunctor U).map α = 0) : α = 0 := by
  have : (kernel α).IsQuasicoherent := Scheme.Modules.isQuasicoherent_kernel α
  have : (Limits.image α).IsQuasicoherent := Scheme.Modules.isQuasicoherent_image α
  have hepi : Epi (kernel.ι α) := epi_of_forall_sectionsFunctor (kernel.ι α) fun x ↦ by
    obtain ⟨U, hxU, hU, hαU⟩ := h x
    refine ⟨U, hxU, hU, ?_⟩
    have hSK := shortExact_sectionsFunctor_of_shortExact hU (shortExact_kernel_factorThruImage α)
    have hSI := shortExact_sectionsFunctor_of_shortExact hU (shortExact_image_cokernel α)
    have hfac0 : (sectionsFunctor U).map (Limits.factorThruImage α) = 0 := by
      have : Mono ((sectionsFunctor U).map (Limits.image.ι α)) := hSI.mono_f
      apply (cancel_mono ((sectionsFunctor U).map (Limits.image.ι α))).mp
      rw [← CategoryTheory.Functor.map_comp, Limits.image.fac, zero_comp, hαU]
    have hcond : 𝟙 ((sectionsFunctor U).obj A) ≫
        (sectionsFunctor U).map (Limits.factorThruImage α) = 0 := by
      rw [Category.id_comp, hfac0]
    let r : (sectionsFunctor U).obj A ⟶ (sectionsFunctor U).obj (kernel α) :=
      hSK.fIsKernel.lift (KernelFork.ofι (𝟙 _) hcond)
    have hr : r ≫ (sectionsFunctor U).map (kernel.ι α) = 𝟙 _ :=
      hSK.fIsKernel.fac (KernelFork.ofι (𝟙 _) hcond) WalkingParallelPair.zero
    exact epi_of_epi_fac hr
  exact (cancel_epi (kernel.ι α)).mp (by simp)

end SymmetricPowerSheaves

end AlgebraicGeometry
