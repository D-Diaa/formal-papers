/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.WeylGroup
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import TauCeti.Algebra.Module.GradedModule.Coarsen
public import TauCeti.Algebra.Module.GradedModule.Quotient
public import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
public import TauCeti.LinearAlgebra.SymmetricAlgebra.DividedDifference
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Grading
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Noetherian
public import TauCeti.LinearAlgebra.SymmetricAlgebra.UniqueFactorization
public import TauCeti.RingTheory.GradedAlgebra.Coarsen
public import PaperLib.RepresentationTheory.KazhdanLusztig.NilHecke

/-!
# The Graded Polynomial Ring for Soergel Bimodules

For a vector space `N` over a field `F`, this file sets up the `ℤ`-graded polynomial ring
`soergelRing F N := SymmetricAlgebra F N` with linear forms `N` placed in degree `2`:
`R = ⨁_{n ≥ 0} R^{2n}`, where `R^{2n} = Sym^n(N)`.

For a finite crystallographic reduced root system `P : RootPairing ι F M N` over a characteristic
zero field `F`, we also equip `soergelRing F N` with the faithful degree-preserving left action
of `P.weylGroup`, simple Demazure operators `∂_i` (`NilHecke.DemazureOperator`), the Frobenius
element `Λ_i = (1/2) α_i^∨ ∈ R^2`, and the graded `s_i`-invariant subalgebra `R^{s_i}`.

## Main definitions

* `SoergelBimodule.soergelRing`: the polynomial ring `SymmetricAlgebra F N`.
* `SoergelBimodule.soergelGrading`: the `ℤ`-grading of `soergelRing F N` with `N` in degree `2`,
  obtained via `TauCeti.coarsenGrading` along `n ↦ 2 * (n : ℤ)`.
* `SoergelBimodule.weylCoweightEquiv`, `SoergelBimodule.weylAlgEquiv`: the faithful left action
  of `P.weylGroup` on `N` and by degree-preserving `F`-algebra automorphisms on `soergelRing F N`.
* `SoergelBimodule.demazureOp`, `SoergelBimodule.halfCoroot`,
  `SoergelBimodule.invariantsSubalgebra`: the simple Demazure operators `∂_i` (homogeneous of
  degree `-2`), the Frobenius element `Λ_i = (1/2) α_i^∨ ∈ R^2` with `∂_i(Λ_i) = 1`, and the
  `s_i`-invariant subalgebra `R^{s_i}`.

## Main results

* `SoergelBimodule.finiteDimensional_soergelGrading`: every homogeneous piece `R^k` is
  finite-dimensional.
* `SoergelBimodule.frobenius_decomp`: every `f ∈ R` decomposes uniquely as `a + b * Λ_i` with
  `a, b ∈ R^{s_i}`, given explicitly by `b = ∂_i(f)` and `a = ∂_i(f * Λ_i)`.
* `SoergelBimodule.dvd_mul_iff_of_linearIndependent_ι`: linearly independent linear forms in `N`
  are coprime in `soergelRing F N`.
-/

public section

namespace SoergelBimodule

open RootPairing TauCeti Module

/-! ### The Doubled-Degree Polynomial Ring `R = Sym(N)` -/

section PolynomialRing

variable (F N : Type*) [Field F] [AddCommGroup N] [Module F N]

/-- The additive doubling homomorphism `n ↦ 2 * (n : ℤ)` used to grade `SymmetricAlgebra F N`
with linear forms in degree `2`. -/
def soergelDoubleHom : ℕ →+ ℤ :=
  (Nat.castAddMonoidHom ℤ).comp (AddMonoidHom.mulLeft 2)

@[simp]
theorem soergelDoubleHom_apply (n : ℕ) : soergelDoubleHom n = 2 * (n : ℤ) := by
  simp [soergelDoubleHom]

theorem soergelDoubleHom_injective : Function.Injective soergelDoubleHom := by
  intro a b h
  simp only [soergelDoubleHom_apply] at h
  omega

/-- The polynomial ring `R := SymmetricAlgebra F N` attached to a vector space `N` over `F`. -/
abbrev soergelRing : Type _ := SymmetricAlgebra F N

/-- The `ℤ`-grading on `soergelRing F N` placing `N` in degree `2`:
`R^{2n} = Sym^n(N)` and `R^k = 0` when `k < 0` or `k` is odd. -/
abbrev soergelGrading : ℤ → Submodule F (soergelRing F N) :=
  TauCeti.coarsenGrading (TauCeti.SymmetricAlgebra.homogeneousSubmodule F N) soergelDoubleHom

noncomputable instance instGradedAlgebraSoergelGrading :
    GradedAlgebra (soergelGrading F N) :=
  inferInstance

/-- The internal grading of `soergelRing F N` as a `TauCeti.InternalGrading`. -/
noncomputable def soergelInternalGrading : TauCeti.InternalGrading F (soergelRing F N) ℤ :=
  TauCeti.InternalGrading.ofDecomposition (soergelGrading F N)

@[simp]
theorem soergelInternalGrading_piece (k : ℤ) :
    (soergelInternalGrading F N).piece k = soergelGrading F N k :=
  congrFun (TauCeti.InternalGrading.ofDecomposition_piece (soergelGrading F N)) k

/-- At an even nonnegative degree `2 * n`, `soergelGrading F N (2 * n)` is `Sym^n(N)`. -/
@[simp]
theorem soergelGrading_two_mul (n : ℕ) :
    soergelGrading F N (2 * (n : ℤ)) = TauCeti.SymmetricAlgebra.homogeneousSubmodule F N n := by
  apply le_antisymm
  · refine TauCeti.coarsenGrading_le_iff.mpr fun m hm ↦ ?_
    have hmn : m = n := soergelDoubleHom_injective (by simpa using hm)
    subst hmn
    exact le_rfl
  · exact TauCeti.le_coarsenGrading _ soergelDoubleHom n

/-- Negative degrees vanish in `soergelGrading F N`. -/
theorem soergelGrading_eq_bot_of_neg {k : ℤ} (hk : k < 0) : soergelGrading F N k = ⊥ := by
  rw [eq_bot_iff]
  refine TauCeti.coarsenGrading_le_iff.mpr fun m hm ↦ ?_
  simp only [soergelDoubleHom_apply] at hm
  omega

/-- Odd degrees vanish in `soergelGrading F N`. -/
theorem soergelGrading_eq_bot_of_not_even {k : ℤ} (hk : ¬ Even k) :
    soergelGrading F N k = ⊥ := by
  rw [eq_bot_iff]
  refine TauCeti.coarsenGrading_le_iff.mpr fun m hm ↦ ?_
  exfalso
  apply hk
  refine ⟨m, ?_⟩
  simp only [soergelDoubleHom_apply] at hm
  omega

/-- Every linear element `ι y` (`y ∈ N`) is homogeneous of degree `2`. -/
theorem ι_mem_soergelGrading_two (y : N) :
    SymmetricAlgebra.ι F N y ∈ soergelGrading F N 2 := by
  have h2 : (2 : ℤ) = 2 * ((1 : ℕ) : ℤ) := rfl
  rw [h2, soergelGrading_two_mul]
  exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule F N y

/-- The degree-`0` piece is the range of `algebraMap F (soergelRing F N)`. -/
theorem soergelGrading_zero_eq_range :
    soergelGrading F N 0 = LinearMap.range (Algebra.linearMap F (soergelRing F N)) := by
  have h0 : (0 : ℤ) = 2 * ((0 : ℕ) : ℤ) := rfl
  rw [h0, soergelGrading_two_mul, TauCeti.SymmetricAlgebra.homogeneousSubmodule, pow_zero]
  exact Submodule.one_eq_range

/-- Scalars sit in degree `0`. -/
theorem algebraMap_mem_soergelGrading_zero (c : F) :
    algebraMap F (soergelRing F N) c ∈ soergelGrading F N 0 := by
  rw [soergelGrading_zero_eq_range]
  exact ⟨c, rfl⟩

/-- `soergelRing F N` is an integral domain. -/
instance instIsDomainSoergelRing : IsDomain (soergelRing F N) :=
  (SymmetricAlgebra.equivMvPolynomial (Module.Free.chooseBasis F N)).toRingEquiv.isDomain

/-- Every homogeneous piece of `soergelRing F N` is finite-dimensional when `N` is. -/
theorem finiteDimensional_soergelGrading [FiniteDimensional F N] (k : ℤ) :
    FiniteDimensional F (soergelGrading F N k) := by
  by_cases hneg : k < 0
  · rw [soergelGrading_eq_bot_of_neg F N hneg]; infer_instance
  · by_cases hev : Even k
    · obtain ⟨m, rfl⟩ := hev
      have heq : m + m = 2 * ((m.toNat : ℕ) : ℤ) := by omega
      rw [heq, soergelGrading_two_mul]
      infer_instance
    · rw [soergelGrading_eq_bot_of_not_even F N hev]; infer_instance

/-- Coprimality of linearly independent linear forms in `soergelRing F N`:
if `u₁, u₂ ∈ N` are linearly independent, then `ι u₁ ∣ ι u₂ * a ↔ ι u₁ ∣ a`. -/
theorem dvd_mul_iff_of_linearIndependent_ι {u₁ u₂ : N}
    (hli : LinearIndependent F ![u₁, u₂]) (a : soergelRing F N) :
    SymmetricAlgebra.ι F N u₁ ∣ SymmetricAlgebra.ι F N u₂ * a ↔
      SymmetricAlgebra.ι F N u₁ ∣ a := by
  classical
  let s : Set N := Set.range ![u₁, u₂]
  have hsli : LinearIndepOn F id s := by
    have hinj : Function.Injective ![u₁, u₂] := hli.injective
    exact (linearIndepOn_id_range_iff hinj).mpr hli
  let B := Module.Basis.extend hsli
  have hu₁ : u₁ ∈ s := ⟨0, rfl⟩
  have hu₂ : u₂ ∈ s := ⟨1, rfl⟩
  let i₁ : hsli.extend (Set.subset_univ s) :=
    ⟨u₁, hsli.subset_extend (Set.subset_univ s) hu₁⟩
  let i₂ : hsli.extend (Set.subset_univ s) :=
    ⟨u₂, hsli.subset_extend (Set.subset_univ s) hu₂⟩
  have hBi₁ : B i₁ = u₁ := Module.Basis.extend_apply_self hsli _
  have hBi₂ : B i₂ = u₂ := Module.Basis.extend_apply_self hsli _
  have hne : i₁ ≠ i₂ := by
    intro h
    have hval : u₁ = u₂ := congrArg Subtype.val h
    have h01 : (0 : Fin 2) = 1 := hli.injective hval
    exact absurd h01 (by decide)
  have hpow :=
    SymmetricAlgebra.ι_basis_pow_dvd_ι_basis_pow_mul_iff B hne (k := 1) (l := 1) (a := a)
  simpa only [pow_one, hBi₁, hBi₂] using hpow

end PolynomialRing

/-! ### Left Action of `P.weylGroup` on `N` and `soergelRing F N` -/

section WeylAction

variable {ι F M N : Type*} [Field F] [AddCommGroup M] [Module F M]
  [AddCommGroup N] [Module F N] (P : RootPairing ι F M N)

/-- Finite-dimensionality of `M` for a finite root system. -/
theorem finiteDimensional_weight [Finite ι] [P.IsRootSystem] : FiniteDimensional F M := by
  have hfin : (Set.range P.root).Finite := Set.finite_range P.root
  have _ : FiniteDimensional F (Submodule.span F (Set.range P.root)) :=
    FiniteDimensional.span_of_finite F hfin
  have htop : Submodule.span F (Set.range P.root) = ⊤ :=
    RootPairing.IsRootSystem.span_root_eq_top (P := P)
  exact Module.Finite.equiv ((LinearEquiv.ofEq _ _ htop).trans Submodule.topEquiv)

/-- Finite-dimensionality of `N` for a finite root system. -/
theorem finiteDimensional_coweight [Finite ι] [P.IsRootSystem] : FiniteDimensional F N := by
  have hfin : (Set.range P.coroot).Finite := Set.finite_range P.coroot
  have _ : FiniteDimensional F (Submodule.span F (Set.range P.coroot)) :=
    FiniteDimensional.span_of_finite F hfin
  have htop : Submodule.span F (Set.range P.coroot) = ⊤ :=
    RootPairing.IsRootSystem.span_coroot_eq_top (P := P)
  exact Module.Finite.equiv ((LinearEquiv.ofEq _ _ htop).trans Submodule.topEquiv)

/-- The faithful left linear representation of `P.weylGroup` on the coweight space `N`,
sending `w` to `(w⁻¹).coweightEquiv` (so each reflection `ofIdx i` acts as `P.coreflection i`). -/
noncomputable def weylCoweightEquiv (w : P.weylGroup) : N ≃ₗ[F] N :=
  ((w⁻¹ : P.weylGroup) : RootPairing.Aut P).coweightEquiv

/-- `weylCoweightEquiv` packaged as a group homomorphism `P.weylGroup →* (N ≃ₗ[F] N)`. -/
noncomputable def weylCoweightHom : P.weylGroup →* (N ≃ₗ[F] N) where
  toFun := weylCoweightEquiv P
  map_one' := by
    ext y
    simp [weylCoweightEquiv]
  map_mul' x y := by
    ext z
    change ((((x * y)⁻¹ : P.weylGroup) : RootPairing.Aut P).coweightEquiv) z =
      (((x⁻¹ : P.weylGroup) : RootPairing.Aut P).coweightEquiv)
        ((((y⁻¹ : P.weylGroup) : RootPairing.Aut P).coweightEquiv) z)
    rw [mul_inv_rev]
    rfl

@[simp]
theorem weylCoweightEquiv_one (y : N) : weylCoweightEquiv P 1 y = y :=
  congrArg (fun e : N ≃ₗ[F] N ↦ e y) (weylCoweightHom P).map_one

@[simp]
theorem weylCoweightEquiv_mul (x y : P.weylGroup) (z : N) :
    weylCoweightEquiv P (x * y) z = weylCoweightEquiv P x (weylCoweightEquiv P y z) :=
  congrArg (fun e : N ≃ₗ[F] N ↦ e z) ((weylCoweightHom P).map_mul x y)

@[simp]
theorem weylCoweightEquiv_inv (w : P.weylGroup) :
    (weylCoweightEquiv P w).symm = weylCoweightEquiv P w⁻¹ := by
  apply LinearEquiv.ext
  intro y
  exact (LinearEquiv.symm_apply_eq _).mpr (by
    rw [← weylCoweightEquiv_mul, mul_inv_cancel, weylCoweightEquiv_one])

@[simp]
theorem weylCoweightEquiv_ofIdx (i : ι) :
    weylCoweightEquiv P (RootPairing.weylGroup.ofIdx P i) = P.coreflection i := by
  have hinv : (RootPairing.weylGroup.ofIdx P i)⁻¹ = RootPairing.weylGroup.ofIdx P i := by
    apply Subtype.ext
    exact RootPairing.Equiv.reflection_inv P i
  change (((RootPairing.weylGroup.ofIdx P i)⁻¹ : P.weylGroup) :
    RootPairing.Aut P).coweightEquiv = _
  rw [hinv]
  exact RootPairing.Equiv.reflection_coweightEquiv P i

/-- `weylCoweightEquiv` is faithful on `P.weylGroup`. -/
theorem weylCoweightEquiv_injective : Function.Injective (weylCoweightEquiv P) := by
  intro x y h
  have hinv : (x⁻¹ : P.weylGroup) = y⁻¹ := by
    apply Subtype.ext
    apply RootPairing.Equiv.coweightHom_injective P
    exact congrArg MulOpposite.op h
  exact inv_injective hinv

/-- Pairing invariance: `⟨w • m, weylCoweightEquiv w n⟩ = ⟨m, n⟩`. -/
@[simp]
theorem toLinearMap_smul_weylCoweightEquiv (w : P.weylGroup) (m : M) (n : N) :
    P.toLinearMap (w • m) (weylCoweightEquiv P w n) = P.toLinearMap m n := by
  have hcompat := (w : RootPairing.Aut P).toLinearMap_weightEquiv m (weylCoweightEquiv P w n)
  have hcoweight : (w : RootPairing.Aut P).coweightEquiv (weylCoweightEquiv P w n) = n := by
    change (w : RootPairing.Aut P).coweightEquiv
      (((w⁻¹ : P.weylGroup) : RootPairing.Aut P).coweightEquiv n) = n
    simp
  change P.toLinearMap ((w : RootPairing.Aut P).weightEquiv m) (weylCoweightEquiv P w n) = _
  rw [hcompat, hcoweight]

/-- The left action of `P.weylGroup` on `soergelRing F N` by graded `F`-algebra automorphisms. -/
noncomputable def weylAlgEquiv (w : P.weylGroup) : soergelRing F N ≃ₐ[F] soergelRing F N :=
  AlgEquiv.ofAlgHom
    (SymmetricAlgebra.map F (weylCoweightEquiv P w).toLinearMap)
    (SymmetricAlgebra.map F (weylCoweightEquiv P w⁻¹).toLinearMap)
    (SymmetricAlgebra.algHom_ext (LinearMap.ext fun y ↦ by
      change SymmetricAlgebra.map F (weylCoweightEquiv P w).toLinearMap
        (SymmetricAlgebra.map F (weylCoweightEquiv P w⁻¹).toLinearMap (SymmetricAlgebra.ι F N y)) =
        SymmetricAlgebra.ι F N y
      simp only [SymmetricAlgebra.map_apply_ι, LinearEquiv.coe_coe,
        ← weylCoweightEquiv_mul, mul_inv_cancel, weylCoweightEquiv_one]))
    (SymmetricAlgebra.algHom_ext (LinearMap.ext fun y ↦ by
      change SymmetricAlgebra.map F (weylCoweightEquiv P w⁻¹).toLinearMap
        (SymmetricAlgebra.map F (weylCoweightEquiv P w).toLinearMap (SymmetricAlgebra.ι F N y)) =
        SymmetricAlgebra.ι F N y
      simp only [SymmetricAlgebra.map_apply_ι, LinearEquiv.coe_coe,
        ← weylCoweightEquiv_mul, inv_mul_cancel, weylCoweightEquiv_one]))

@[simp]
theorem weylAlgEquiv_ι (w : P.weylGroup) (y : N) :
    weylAlgEquiv P w (SymmetricAlgebra.ι F N y) =
      SymmetricAlgebra.ι F N (weylCoweightEquiv P w y) := by
  simp [weylAlgEquiv]

@[simp]
theorem weylAlgEquiv_one (f : soergelRing F N) : weylAlgEquiv P 1 f = f := by
  have h : (weylAlgEquiv P 1).toAlgHom = AlgHom.id F (soergelRing F N) :=
    SymmetricAlgebra.algHom_ext (LinearMap.ext fun y ↦ by simp)
  exact AlgHom.congr_fun h f

@[simp]
theorem weylAlgEquiv_mul (x y : P.weylGroup) (f : soergelRing F N) :
    weylAlgEquiv P (x * y) f = weylAlgEquiv P x (weylAlgEquiv P y f) := by
  have h : (weylAlgEquiv P (x * y)).toAlgHom =
      (weylAlgEquiv P x).toAlgHom.comp (weylAlgEquiv P y).toAlgHom :=
    SymmetricAlgebra.algHom_ext (LinearMap.ext fun z ↦ by simp)
  exact AlgHom.congr_fun h f

@[simp]
theorem weylAlgEquiv_symm (w : P.weylGroup) :
    (weylAlgEquiv P w).symm = weylAlgEquiv P w⁻¹ := by
  ext f
  apply (weylAlgEquiv P w).injective
  simp [← weylAlgEquiv_mul]

/-- Every Weyl group element preserves every homogeneous piece of `soergelGrading F N`. -/
theorem weylAlgEquiv_mem_soergelGrading (w : P.weylGroup) {k : ℤ} {f : soergelRing F N}
    (hf : f ∈ soergelGrading F N k) : weylAlgEquiv P w f ∈ soergelGrading F N k := by
  by_cases hneg : k < 0
  · rw [soergelGrading_eq_bot_of_neg F N hneg] at hf ⊢
    rw [Submodule.mem_bot] at hf
    rw [hf, map_zero]
    exact Submodule.zero_mem _
  · by_cases hev : Even k
    · obtain ⟨m, rfl⟩ := hev
      have heq : m + m = 2 * ((m.toNat : ℕ) : ℤ) := by omega
      rw [heq, soergelGrading_two_mul] at hf ⊢
      exact TauCeti.SymmetricAlgebra.map_mem_homogeneousSubmodule
        (weylCoweightEquiv P w).toLinearMap hf
    · rw [soergelGrading_eq_bot_of_not_even F N hev] at hf ⊢
      rw [Submodule.mem_bot] at hf
      rw [hf, map_zero]
      exact Submodule.zero_mem _

theorem weylAlgEquiv_mem_soergelGrading_iff (w : P.weylGroup) {k : ℤ} {f : soergelRing F N} :
    weylAlgEquiv P w f ∈ soergelGrading F N k ↔ f ∈ soergelGrading F N k :=
  ⟨fun h ↦ by
    have h' := weylAlgEquiv_mem_soergelGrading P w⁻¹ h
    rwa [← weylAlgEquiv_mul, inv_mul_cancel, weylAlgEquiv_one] at h',
   weylAlgEquiv_mem_soergelGrading P w⟩

end WeylAction

/-! ### Simple Demazure Operators and Frobenius Structure over `R^{s_i}` -/

section Demazure

variable {ι F M N : Type*} [Field F] [AddCommGroup M] [Module F M]
  [AddCommGroup N] [Module F N] (P : RootPairing ι F M N)

private lemma coreflection_sub_mem (i : ι) (y : N) :
    y - P.coreflection i y ∈ F ∙ P.coroot i := by
  rw [P.coreflection_apply, sub_sub_cancel]
  exact Submodule.mem_span_singleton.mpr ⟨P.root' i y, rfl⟩

/-- The half-coroot linear form `Λ_i := (1/2) • α_i^∨ ∈ R^2`, satisfying `s_i(Λ_i) = -Λ_i`
and `∂_i(Λ_i) = 1`. -/
noncomputable def halfCoroot (i : ι) : soergelRing F N :=
  SymmetricAlgebra.ι F N ((2 : F)⁻¹ • P.coroot i)

/-- Explicit formula identifying `halfCoroot P i` with `ι ((2 : F)⁻¹ • P.coroot i)`. -/
theorem halfCoroot_eq (i : ι) :
    halfCoroot P i = SymmetricAlgebra.ι F N ((2 : F)⁻¹ • P.coroot i) := by
  rw [halfCoroot]

theorem halfCoroot_mem_soergelGrading_two (i : ι) :
    halfCoroot P i ∈ soergelGrading F N 2 :=
  ι_mem_soergelGrading_two F N _

@[simp]
theorem weylAlgEquiv_ofIdx_halfCoroot (i : ι) :
    weylAlgEquiv P (RootPairing.weylGroup.ofIdx P i) (halfCoroot P i) = -halfCoroot P i := by
  rw [halfCoroot, weylAlgEquiv_ι, weylCoweightEquiv_ofIdx, map_smul, P.coreflection_apply_self,
    smul_neg, map_neg]

/-- The `s_i`-invariant `F`-subalgebra `R^{s_i} ⊆ R`. -/
noncomputable def invariantsSubalgebra (i : ι) : Subalgebra F (soergelRing F N) where
  carrier := {f | weylAlgEquiv P (RootPairing.weylGroup.ofIdx P i) f = f}
  mul_mem' {a b} ha hb := by
    change weylAlgEquiv P _ (a * b) = a * b
    rw [map_mul, ha, hb]
  one_mem' := map_one _
  add_mem' {a b} ha hb := by
    change weylAlgEquiv P _ (a + b) = a + b
    rw [map_add, ha, hb]
  zero_mem' := map_zero _
  algebraMap_mem' c := (weylAlgEquiv P _).commutes c

@[simp]
theorem mem_invariantsSubalgebra (i : ι) (f : soergelRing F N) :
    f ∈ invariantsSubalgebra P i ↔
      weylAlgEquiv P (RootPairing.weylGroup.ofIdx P i) f = f :=
  Iff.rfl

/-- `halfCoroot P i ^ 2` lies in `R^{s_i}`. -/
theorem halfCoroot_sq_mem_invariants (i : ι) :
    halfCoroot P i * halfCoroot P i ∈ invariantsSubalgebra P i := by
  rw [mem_invariantsSubalgebra, map_mul, weylAlgEquiv_ofIdx_halfCoroot, neg_mul_neg]

/-- The `ℤ`-grading on `invariantsSubalgebra P i` induced from `soergelGrading F N`. -/
noncomputable def invariantsGrading (i : ι) (k : ℤ) :
    Submodule F (invariantsSubalgebra P i) :=
  (soergelGrading F N k).comap (invariantsSubalgebra P i).val.toLinearMap

theorem isHomogeneous_invariantsSubalgebra (i : ι) :
    DirectSum.SetLike.IsHomogeneous (soergelInternalGrading F N).piece
      (invariantsSubalgebra P i).toSubmodule := by
  have heq : (invariantsSubalgebra P i).toSubmodule =
      LinearMap.ker (LinearMap.id -
        (weylAlgEquiv P (RootPairing.weylGroup.ofIdx P i)).toLinearMap) := by
    ext f
    rw [Subalgebra.mem_toSubmodule, mem_invariantsSubalgebra, LinearMap.mem_ker,
      LinearMap.sub_apply, LinearMap.id_apply, AlgEquiv.toLinearMap_apply, sub_eq_zero, eq_comm]
  rw [heq]
  have hhom : TauCeti.LinearMap.IsHomogeneous
      (LinearMap.id - (weylAlgEquiv P (RootPairing.weylGroup.ofIdx P i)).toLinearMap)
      (soergelInternalGrading F N).piece (soergelInternalGrading F N).piece 0 := by
    rw [TauCeti.LinearMap.isHomogeneous_def]
    intro k x hx
    rw [add_zero, soergelInternalGrading_piece]
    rw [soergelInternalGrading_piece] at hx
    exact Submodule.sub_mem _ hx (weylAlgEquiv_mem_soergelGrading P _ hx)
  exact hhom.isHomogeneous_ker (G := soergelInternalGrading F N)

/-- The internal grading on `invariantsSubalgebra P i` as a homogeneous subalgebra of
`soergelRing F N`. -/
noncomputable def invariantsInternalGrading (i : ι) :
    TauCeti.InternalGrading F (invariantsSubalgebra P i) ℤ :=
  (soergelInternalGrading F N).submodule (invariantsSubalgebra P i).toSubmodule
    (isHomogeneous_invariantsSubalgebra P i)

@[simp]
theorem invariantsInternalGrading_piece (i : ι) (k : ℤ) :
    (invariantsInternalGrading P i).piece k = invariantsGrading P i k := by
  ext x
  simp [invariantsInternalGrading, invariantsGrading]

noncomputable instance instDirectSumDecompositionInvariantsGrading (i : ι) :
    DirectSum.Decomposition (invariantsGrading P i) := by
  have h : invariantsGrading P i = (invariantsInternalGrading P i).piece :=
    funext fun k ↦ (invariantsInternalGrading_piece P i k).symm
  rw [h]
  exact DirectSum.IsInternal.chooseDecomposition _ (invariantsInternalGrading P i).isInternal

noncomputable instance instGradedAlgebraInvariantsGrading (i : ι) :
    GradedAlgebra (invariantsGrading P i) where
  one_mem := by
    change (1 : soergelRing F N) ∈ soergelGrading F N 0
    simpa using algebraMap_mem_soergelGrading_zero F N 1
  mul_mem {k l} {a b} ha hb := by
    change (a : soergelRing F N) * (b : soergelRing F N) ∈ soergelGrading F N (k + l)
    exact SetLike.GradedMul.mul_mem (A := soergelGrading F N) ha hb

variable [CharZero F]

private lemma coroot_ne_zero (i : ι) : P.coroot i ≠ 0 := by
  intro h
  have h2 := P.root_coroot_two i
  rw [h, map_zero] at h2
  exact two_ne_zero h2.symm

private lemma isLeftRegular_ι_coroot (i : ι) :
    IsLeftRegular (SymmetricAlgebra.ι F N (P.coroot i)) :=
  SymmetricAlgebra.isLeftRegular_ι (coroot_ne_zero P i)

/-- The simple Demazure operator `∂_i : R → R` attached to a root index `i`, defined via
`NilHecke.DemazureOperator.ofSymmetricAlgebra` with involution `P.coreflection i` and dividing
linear form `P.coroot i`. -/
noncomputable def demazureOp (i : ι) : _root_.NilHecke.DemazureOperator (soergelRing F N) :=
  _root_.NilHecke.DemazureOperator.ofSymmetricAlgebra
    (P.coreflection i).toLinearMap
    (fun y ↦ P.coreflection_same i y)
    (P.coroot i)
    (P.coreflection_apply_self i)
    (coreflection_sub_mem P i)
    (isLeftRegular_ι_coroot P i)

/-- The involution of `demazureOp P i` agrees with `weylAlgEquiv P (ofIdx P i)`. -/
@[simp]
theorem demazureOp_s_eq (i : ι) (f : soergelRing F N) :
    (demazureOp P i).s f = weylAlgEquiv P (RootPairing.weylGroup.ofIdx P i) f := by
  change SymmetricAlgebra.map F (P.coreflection i).toLinearMap f =
    SymmetricAlgebra.map F (weylCoweightEquiv P (RootPairing.weylGroup.ofIdx P i)).toLinearMap f
  rw [weylCoweightEquiv_ofIdx]

@[simp]
theorem demazureOp_halfCoroot (i : ι) :
    (demazureOp P i).demazure (halfCoroot P i) = 1 := by
  change SymmetricAlgebra.dividedDifference _ _ _ _
    (SymmetricAlgebra.ι F N ((2 : F)⁻¹ • P.coroot i)) = 1
  have hc : (2 : F)⁻¹ • P.coroot i - P.coreflection i ((2 : F)⁻¹ • P.coroot i) =
      (1 : F) • P.coroot i := by
    rw [map_smul, P.coreflection_apply_self, smul_neg, sub_neg_eq_add, ← add_smul, one_smul]
    have hhalf : (2 : F)⁻¹ + (2 : F)⁻¹ = 1 := by
      have h2 : (2 : F) ≠ 0 := two_ne_zero
      field_simp [h2]
      norm_num
    rw [hhalf, one_smul]
  rw [SymmetricAlgebra.dividedDifference_ι hc, map_one]

/-- Evaluation of the Demazure operator `∂_i` on a linear generator `ι y`. -/
@[simp]
theorem demazureOp_ι (i : ι) (y : N) :
    (demazureOp P i).demazure (SymmetricAlgebra.ι F N y) =
      algebraMap F (soergelRing F N) (P.root' i y) := by
  have hc : y - P.coreflection i y = (P.root' i y) • P.coroot i := by
    rw [P.coreflection_apply, sub_sub_cancel]
  exact SymmetricAlgebra.dividedDifference_ι hc

/-- `∂_i(f)` is always `s_i`-invariant. -/
theorem demazureOp_mem_invariants (i : ι) (f : soergelRing F N) :
    (demazureOp P i).demazure f ∈ invariantsSubalgebra P i := by
  rw [mem_invariantsSubalgebra, ← demazureOp_s_eq]
  exact (demazureOp P i).s_demazure f

/-- `∂_i` is `F`-linear. -/
theorem demazureOp_smul (i : ι) (c : F) (f : soergelRing F N) :
    (demazureOp P i).demazure (c • f) = c • (demazureOp P i).demazure f := by
  change SymmetricAlgebra.dividedDifference _ _ _ _ (c • f) = _
  exact map_smul _ c f

/-- `∂_i` is `R^{s_i}`-linear. -/
theorem demazureOp_mul_of_mem_invariants (i : ι) {a : soergelRing F N}
    (ha : a ∈ invariantsSubalgebra P i) (f : soergelRing F N) :
    (demazureOp P i).demazure (a * f) = a * (demazureOp P i).demazure f := by
  have ha' : SymmetricAlgebra.map F (P.coreflection i).toLinearMap a = a := by
    have h := demazureOp_s_eq P i a
    rw [mem_invariantsSubalgebra] at ha
    rw [ha] at h
    exact h
  exact SymmetricAlgebra.dividedDifference_mul_of_map_eq ha' f

/-- `∂_i` vanishes on `R^{s_i}`. -/
theorem demazureOp_eq_zero_of_mem_invariants (i : ι) {a : soergelRing F N}
    (ha : a ∈ invariantsSubalgebra P i) : (demazureOp P i).demazure a = 0 := by
  have ha' : SymmetricAlgebra.map F (P.coreflection i).toLinearMap a = a := by
    have h := demazureOp_s_eq P i a
    rw [mem_invariantsSubalgebra] at ha
    rw [ha] at h
    exact h
  exact SymmetricAlgebra.dividedDifference_eq_zero_iff.mpr ha'

/-- `∂_i` lowers homogeneous degree in `soergelGrading F N` by `2`. -/
theorem demazureOp_mem_soergelGrading (i : ι) {k : ℤ} {f : soergelRing F N}
    (hf : f ∈ soergelGrading F N k) :
    (demazureOp P i).demazure f ∈ soergelGrading F N (k - 2) := by
  by_cases hneg : k < 0
  · rw [soergelGrading_eq_bot_of_neg F N hneg] at hf
    rw [Submodule.mem_bot] at hf
    rw [hf, map_zero]
    exact Submodule.zero_mem _
  · by_cases hev : Even k
    · obtain ⟨m, rfl⟩ := hev
      have heq : m + m = 2 * ((m.toNat : ℕ) : ℤ) := by omega
      rw [heq, soergelGrading_two_mul] at hf
      cases hn : m.toNat with
      | zero =>
        have h0 : f ∈ LinearMap.range (Algebra.linearMap F (soergelRing F N)) := by
          rw [← soergelGrading_zero_eq_range, show (0 : ℤ) = 2 * ((0 : ℕ) : ℤ) from rfl,
            soergelGrading_two_mul]
          simpa [hn] using hf
        obtain ⟨c, rfl⟩ := h0
        have hinv : algebraMap F (soergelRing F N) c ∈ invariantsSubalgebra P i :=
          (invariantsSubalgebra P i).algebraMap_mem c
        rw [Algebra.linearMap_apply, demazureOp_eq_zero_of_mem_invariants P i hinv]
        exact Submodule.zero_mem _
      | succ r =>
        have hdeg : m + m - 2 = 2 * (r : ℤ) := by omega
        rw [hdeg, soergelGrading_two_mul]
        rw [hn] at hf
        exact SymmetricAlgebra.dividedDifference_mem_homogeneousSubmodule hf
    · rw [soergelGrading_eq_bot_of_not_even F N hev] at hf
      rw [Submodule.mem_bot] at hf
      rw [hf, map_zero]
      exact Submodule.zero_mem _

/-- **Frobenius decomposition over `R^{s_i}`**: every `f ∈ R` satisfies
`f = ∂_i(f * Λ_i) + ∂_i(f) * Λ_i`, with both coefficients in `R^{s_i}`. -/
theorem frobenius_decomp (i : ι) (f : soergelRing F N) :
    f = (demazureOp P i).demazure (f * halfCoroot P i) +
      (demazureOp P i).demazure f * halfCoroot P i := by
  have h1 := (demazureOp P i).demazure_mul f (halfCoroot P i)
  rw [demazureOp_halfCoroot, mul_one, demazureOp_s_eq] at h1
  have h2 : SymmetricAlgebra.ι F N (P.coroot i) * (demazureOp P i).demazure f =
      f - weylAlgEquiv P (RootPairing.weylGroup.ofIdx P i) f := by
    have hmul := SymmetricAlgebra.ι_mul_dividedDifference (σ := (P.coreflection i).toLinearMap)
      (ℓ := P.coroot i) (hσ := coreflection_sub_mem P i) (hℓ := isLeftRegular_ι_coroot P i) f
    rw [← demazureOp_s_eq P i f]
    exact hmul
  have hcoroot : SymmetricAlgebra.ι F N (P.coroot i) = (2 : F) • halfCoroot P i := by
    rw [halfCoroot, ← map_smul, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
  rw [hcoroot, smul_mul_assoc, Algebra.smul_def, mul_comm (halfCoroot P i)] at h2
  have h2' : (2 : F) • ((demazureOp P i).demazure f * halfCoroot P i) =
      f - weylAlgEquiv P (RootPairing.weylGroup.ofIdx P i) f := by
    simpa [Algebra.smul_def, mul_assoc, mul_left_comm, mul_comm] using h2
  have htwo : (2 : F) • ((demazureOp P i).demazure f * halfCoroot P i) =
      (demazureOp P i).demazure f * halfCoroot P i +
        (demazureOp P i).demazure f * halfCoroot P i := by
    rw [two_smul]
  rw [h1]
  have h3 : (demazureOp P i).demazure f * halfCoroot P i +
      weylAlgEquiv P (RootPairing.weylGroup.ofIdx P i) f +
      (demazureOp P i).demazure f * halfCoroot P i = f := by
    have h4 : (demazureOp P i).demazure f * halfCoroot P i +
        (demazureOp P i).demazure f * halfCoroot P i =
        f - weylAlgEquiv P (RootPairing.weylGroup.ofIdx P i) f := htwo.symm.trans h2'
    linear_combination h4
  exact h3.symm

/-- Uniqueness of the Frobenius decomposition `f = a + b * Λ_i` (`a, b ∈ R^{s_i}`). -/
theorem frobenius_decomp_unique (i : ι) {a b : soergelRing F N}
    (ha : a ∈ invariantsSubalgebra P i) (hb : b ∈ invariantsSubalgebra P i) :
    (demazureOp P i).demazure (a + b * halfCoroot P i) = b ∧
    (demazureOp P i).demazure ((a + b * halfCoroot P i) * halfCoroot P i) = a := by
  constructor
  · rw [map_add, demazureOp_eq_zero_of_mem_invariants P i ha, zero_add,
      demazureOp_mul_of_mem_invariants P i hb, demazureOp_halfCoroot, mul_one]
  · rw [add_mul, mul_assoc, map_add,
      demazureOp_mul_of_mem_invariants P i ha, demazureOp_halfCoroot, mul_one,
      demazureOp_eq_zero_of_mem_invariants P i
        ((invariantsSubalgebra P i).mul_mem hb (halfCoroot_sq_mem_invariants P i)), add_zero]

end Demazure

end SoergelBimodule
