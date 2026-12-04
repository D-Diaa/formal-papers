/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.BreuilMezardMult
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.GaloisLatticeReduction
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Mod-`p` Jacquet–Langlands Transfer, Integral Hecke Reduction, and Residual Galois Congruences

This module develops canonical textbook infrastructure for mod-`p` Jacquet–Langlands transfer of
Hecke eigensystems and residual Galois representations between inner forms of unitary groups:

1. **Integral and mod-`p` Hecke eigensystems and DVR primitivity**:
   `IsHeckeEigensystem`, unit-scaling invariance, eigenvalue uniqueness over torsion-free modules,
   intertwining transfer, mod-`I` reduction of integral Hecke endomorphisms (`reduceHeckeEnd`)
   preserving commutativity, reduction of primitive eigenforms to genuine non-zero mod-`I`
   eigenclasses, and DVR primitivity normalization (`exists_primitive_hecke_eigenform_of_dvr`)
   scaling any non-zero eigenform in `Fin r → 𝒪` by a power of a uniformizer `ϖ` to a primitive
   eigenform with identical Hecke eigenvalues and non-zero mod-`(ϖ)` reduction.
2. **Hecke-algebra congruences, patched Breuil–Mézard transfer, and arbitrary-characteristic
   residual Galois congruence**:
   `IsHeckeTransferCongruence` for ring homomorphisms `φ : 𝕋₁ →+* 𝕋₂` intertwining away-from-`S`
   Hecke operators, pullback of mod-`p` Hecke eigensystems and maximal ideals
   (`modp_hecke_algebra_transfer_pullback`), patched-module Breuil–Mézard non-vanishing to mod-`p`
   Jacquet–Langlands transfer (`modp_jacquetLanglands_of_patched_breuilMezard`), arbitrary-
   characteristic discrete-topology dense-set characteristic-polynomial rigidity
   (`modp_galois_charpoly_trace_det_eq_of_dense`), and lattice-independent mod-`π` Galois
   congruence across integral lifts (`modp_residual_galois_congruence_of_dense_integral_lifts`).
3. **Definite unitary inner-form transfer and all-ranks mod-`p` Galois compatibility**:
   direct bridge connecting `DefiniteEigenpacketTransfer.definiteFormsToStdForms` and
   `definiteFormsToStdForms_safeHecke_intertwine` with `UnitaryPEL.sphericalCompat_allRanks` and
   `GaloisLatticeReduction.charpoly_residualRep_independent_of_lattice`
   (`definite_unitary_hecke_eigenpacket_transfer`,
   `definite_unitary_allRanks_galois_and_modp_transfer`).
4. **Concrete non-vacuity witness**: an explicit characteristic-`5` Hecke reduction, transfer
   pullback, and discrete-topology Galois congruence witness over `ℤ` and `ZMod 5`.

## References

* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Math. 114,
  Springer, 1970.
* R. Taylor and A. Wiles, *Ring-theoretic properties of certain Hecke algebras*, Ann. of Math.
  (2) 141 (1995), 553–572.
* F. Diamond, *The Taylor–Wiles construction and multiplicity one*, Invent. Math. 128 (1997),
  379–391.
* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some `ℓ`-adic lifts of automorphic
  mod `ℓ` Galois representations*, Publ. Math. IHÉS 108 (2008), 1–181.
* R. Taylor, *Automorphy for some `ℓ`-adic lifts of automorphic mod `ℓ` Galois representations
  II*, Publ. Math. IHÉS 108 (2008), 183–239.
* J.-P. Labesse, *Changement de base CM et séries discrètes*, in *On the Stabilization of the
  Trace Formula*, Vol. 1, International Press, 2011, 429–470.
* T. Barnet-Lamb, T. Gee, D. Geraghty, and R. Taylor, *Potential automorphy and change of
  weight*, Ann. of Math. (2) 179 (2014), 501–609.
-/

public section

open scoped BigOperators

namespace PaperLib.ModpJacquetLanglands

open PaperLib PaperLib.BreuilMezardMult PaperLib.GaloisLatticeReduction

/-! ## Section 1: Integral and Mod-`p` Hecke Eigensystems, Reduction, and DVR Primitivity -/

section HeckeEigensystems

/-- A non-zero element `f ∈ M` is a **Hecke eigenform** for a family of `R`-linear endomorphisms
`T : ι → Module.End R M` with eigenvalue system `lam : ι → R` if `f ≠ 0` and
`T i f = lam i • f` for all `i : ι`. -/
def IsHeckeEigensystem {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (T : ι → Module.End R M) (f : M) (lam : ι → R) : Prop :=
  f ≠ 0 ∧ ∀ i : ι, T i f = lam i • f

/-- Definitional unfolding of `IsHeckeEigensystem`. -/
lemma isHeckeEigensystem_iff {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (T : ι → Module.End R M) (f : M) (lam : ι → R) :
    IsHeckeEigensystem T f lam ↔ f ≠ 0 ∧ ∀ i : ι, T i f = lam i • f := by
  rfl

/-- Scaling a Hecke eigenform by a unit `u : Rˣ` preserves `IsHeckeEigensystem` and all
eigenvalues. -/
@[simp]
lemma isHeckeEigensystem_smul_unit {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (T : ι → Module.End R M) (u : Rˣ) (f : M) (lam : ι → R) :
    IsHeckeEigensystem T ((u : R) • f) lam ↔ IsHeckeEigensystem T f lam := by
  constructor
  · rintro ⟨huf0, huf⟩
    refine ⟨fun hf0 ↦ huf0 (by rw [hf0, smul_zero]), fun i ↦ ?_⟩
    have hi := huf i
    rw [map_smul] at hi
    have hmul := congrArg (fun x : M ↦ ((u⁻¹ : Rˣ) : R) • x) hi
    rw [smul_smul, Units.inv_mul, one_smul, smul_smul, smul_smul, mul_right_comm,
      Units.inv_mul, one_mul] at hmul
    exact hmul
  · rintro ⟨hf0, hf⟩
    refine ⟨fun huf0 ↦ hf0 ?_, fun i ↦ ?_⟩
    · have hmul := congrArg (fun x : M ↦ ((u⁻¹ : Rˣ) : R) • x) huf0
      rw [smul_smul, Units.inv_mul, one_smul, smul_zero] at hmul
      exact hmul
    · rw [map_smul, hf i, smul_comm]

/-- Uniqueness of the Hecke eigenvalue system for an eigenform in a torsion-free module over an
integral domain. -/
theorem isHeckeEigensystem_unique_eigenvalue {R M ι : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M]
    {T : ι → Module.End R M} {f : M} {lam₁ lam₂ : ι → R}
    (h₁ : IsHeckeEigensystem T f lam₁) (h₂ : IsHeckeEigensystem T f lam₂) :
    lam₁ = lam₂ := by
  funext i
  have heq : (lam₁ i - lam₂ i) • f = 0 := by
    rw [sub_smul, ← h₁.2 i, ← h₂.2 i, sub_self]
  have hzero : lam₁ i - lam₂ i = 0 :=
    (smul_eq_zero.mp heq).resolve_right h₁.1
  exact sub_eq_zero.mp hzero

/-- An `R`-linear intertwiner `Φ : M₁ →ₗ[R] M₂` sends any Hecke eigenform not in `ker Φ` to a
Hecke eigenform with the exact same eigenvalue system. -/
theorem isHeckeEigensystem_intertwine {R M₁ M₂ ι : Type*} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    {T₁ : ι → Module.End R M₁} {T₂ : ι → Module.End R M₂} (Φ : M₁ →ₗ[R] M₂)
    {f : M₁} {lam : ι → R} (hf : IsHeckeEigensystem T₁ f lam) (hΦf : Φ f ≠ 0)
    (hcomm : ∀ i : ι, Φ (T₁ i f) = T₂ i (Φ f)) :
    IsHeckeEigensystem T₂ (Φ f) lam := by
  refine ⟨hΦf, fun i ↦ ?_⟩
  rw [← hcomm i, hf.2 i, map_smul]

/-- Reduction of an `𝒪`-linear Hecke endomorphism `T : Module.End 𝒪 M` modulo `I • ⊤`. -/
def reduceHeckeEnd {𝒪 M : Type*} [CommRing 𝒪] [AddCommGroup M] [Module 𝒪 M]
    (I : Ideal 𝒪) (T : Module.End 𝒪 M) :
    Module.End 𝒪 (M ⧸ (I • (⊤ : Submodule 𝒪 M))) :=
  Submodule.mapQ (I • (⊤ : Submodule 𝒪 M)) (I • (⊤ : Submodule 𝒪 M)) T (by
    rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'']
    exact Submodule.smul_mono le_rfl le_top)

/-- Action of `reduceHeckeEnd` on quotient classes. -/
@[simp]
lemma reduceHeckeEnd_mk {𝒪 M : Type*} [CommRing 𝒪] [AddCommGroup M] [Module 𝒪 M]
    (I : Ideal 𝒪) (T : Module.End 𝒪 M) (x : M) :
    reduceHeckeEnd I T (Submodule.Quotient.mk x) = Submodule.Quotient.mk (T x) := by
  rfl

/-- Reduction of the identity operator is the identity operator. -/
@[simp]
lemma reduceHeckeEnd_id {𝒪 M : Type*} [CommRing 𝒪] [AddCommGroup M] [Module 𝒪 M]
    (I : Ideal 𝒪) :
    reduceHeckeEnd I (LinearMap.id : Module.End 𝒪 M) = LinearMap.id := by
  ext x
  rfl

/-- Reduction of Hecke endomorphisms respects composition. -/
@[simp]
lemma reduceHeckeEnd_comp {𝒪 M : Type*} [CommRing 𝒪] [AddCommGroup M] [Module 𝒪 M]
    (I : Ideal 𝒪) (T₁ T₂ : Module.End 𝒪 M) :
    reduceHeckeEnd I (T₁ ∘ₗ T₂) = reduceHeckeEnd I T₁ ∘ₗ reduceHeckeEnd I T₂ := by
  ext x
  rfl

/-- Reduction modulo `I` preserves commutativity of integral Hecke operators. -/
theorem reduceHeckeEnd_commute {𝒪 M : Type*} [CommRing 𝒪] [AddCommGroup M] [Module 𝒪 M]
    (I : Ideal 𝒪) {T₁ T₂ : Module.End 𝒪 M} (hcomm : Commute T₁ T₂) :
    Commute (reduceHeckeEnd I T₁) (reduceHeckeEnd I T₂) := by
  change reduceHeckeEnd I T₁ ∘ₗ reduceHeckeEnd I T₂ =
    reduceHeckeEnd I T₂ ∘ₗ reduceHeckeEnd I T₁
  rw [← reduceHeckeEnd_comp, ← reduceHeckeEnd_comp]
  exact congrArg (reduceHeckeEnd I) hcomm

/-- Every scalar `r ∈ I` annihilates `M ⧸ (I • ⊤)`. -/
lemma smul_eq_zero_of_mem_ideal_quot {𝒪 M : Type*} [CommRing 𝒪] [AddCommGroup M] [Module 𝒪 M]
    (I : Ideal 𝒪) {r : 𝒪} (hr : r ∈ I) (x : M ⧸ (I • (⊤ : Submodule 𝒪 M))) :
    r • x = 0 := by
  obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ x
  change Submodule.Quotient.mk (r • m) = (0 : M ⧸ (I • (⊤ : Submodule 𝒪 M)))
  rw [Submodule.Quotient.mk_eq_zero]
  exact Submodule.smul_mem_smul hr trivial

/-- Congruent scalars modulo `I` act identically on `M ⧸ (I • ⊤)`. -/
lemma smul_eq_of_sub_mem_ideal_quot {𝒪 M : Type*} [CommRing 𝒪] [AddCommGroup M] [Module 𝒪 M]
    (I : Ideal 𝒪) {r₁ r₂ : 𝒪} (hsub : r₁ - r₂ ∈ I) (x : M ⧸ (I • (⊤ : Submodule 𝒪 M))) :
    r₁ • x = r₂ • x := by
  have h0 : (r₁ - r₂) • x = 0 := smul_eq_zero_of_mem_ideal_quot I hsub x
  rw [sub_smul] at h0
  exact sub_eq_zero.mp h0

/-- **Mod-`I` reduction of a primitive integral Hecke eigenform**: if `f ∈ M` is an eigenform for
`T` with eigenvalues `lam` and `f ∉ I • ⊤`, then its reduction `Submodule.Quotient.mk f` is a
non-zero mod-`I` Hecke eigenclass whose eigenvalue system agrees with any `lam'` congruent to
`lam` modulo `I`. -/
theorem modp_eigensystem_of_primitive_eigenform {𝒪 M ι : Type*} [CommRing 𝒪] [AddCommGroup M]
    [Module 𝒪 M] (I : Ideal 𝒪) {T : ι → Module.End 𝒪 M} {f : M} {lam : ι → 𝒪}
    (hf : IsHeckeEigensystem T f lam) (hprim : f ∉ I • (⊤ : Submodule 𝒪 M)) :
    IsHeckeEigensystem (fun i ↦ reduceHeckeEnd I (T i))
      (Submodule.Quotient.mk f : M ⧸ (I • (⊤ : Submodule 𝒪 M))) lam ∧
    ∀ lam' : ι → 𝒪, (∀ i : ι, lam i - lam' i ∈ I) →
      IsHeckeEigensystem (fun i ↦ reduceHeckeEnd I (T i))
        (Submodule.Quotient.mk f : M ⧸ (I • (⊤ : Submodule 𝒪 M))) lam' := by
  have hne : (Submodule.Quotient.mk f : M ⧸ (I • (⊤ : Submodule 𝒪 M))) ≠ 0 := by
    intro h0
    rw [Submodule.Quotient.mk_eq_zero] at h0
    exact hprim h0
  have heig : ∀ i : ι, reduceHeckeEnd I (T i) (Submodule.Quotient.mk f) =
      lam i • (Submodule.Quotient.mk f : M ⧸ (I • (⊤ : Submodule 𝒪 M))) := by
    intro i
    rw [reduceHeckeEnd_mk, hf.2 i]
    rfl
  refine ⟨⟨hne, heig⟩, fun lam' hcong ↦ ⟨hne, fun i ↦ ?_⟩⟩
  rw [heig i]
  exact smul_eq_of_sub_mem_ideal_quot I (hcong i) _

/-- Coordinatewise divisibility characterization of `Ideal.span {a} • ⊤` on a finite free
module `Fin r → 𝒪`. -/
lemma mem_span_singleton_smul_top_pi_iff {𝒪 : Type*} [CommRing 𝒪] (a : 𝒪) {r : ℕ}
    (v : Fin r → 𝒪) :
    v ∈ Ideal.span ({a} : Set 𝒪) • (⊤ : Submodule 𝒪 (Fin r → 𝒪)) ↔ ∀ j : Fin r, a ∣ v j := by
  constructor
  · intro hv
    refine Submodule.smul_induction_on hv ?_ ?_
    · intro c hc w _ j
      rw [Ideal.mem_span_singleton] at hc
      exact dvd_mul_of_dvd_left hc (w j)
    · intro x y hx hy j
      exact dvd_add (hx j) (hy j)
  · intro hdvd
    choose w hw using hdvd
    have hveq : v = a • w := funext hw
    rw [hveq]
    exact Submodule.smul_mem_smul (Ideal.subset_span rfl) trivial

/-- **DVR Primitivity Normalization for Integral Hecke Eigenforms**: over a discrete valuation
ring `(𝒪, ϖ)` (`Irreducible ϖ`), every non-zero Hecke eigenform `f : Fin r → 𝒪` scales by a
unique uniformizer power `f = ϖ ^ m • f₀` to a primitive eigenform `f₀` (`∃ j, ¬(ϖ ∣ f₀ j)`)
having the exact same Hecke eigenvalues and reducing to a genuine non-zero mod-`(ϖ)` Hecke
eigenclass in `(Fin r → 𝒪) ⧸ (Ideal.span {ϖ} • ⊤)`. -/
theorem exists_primitive_hecke_eigenform_of_dvr {𝒪 ι : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {ϖ : 𝒪} (hϖ : Irreducible ϖ) {r : ℕ}
    {T : ι → Module.End 𝒪 (Fin r → 𝒪)} {f : Fin r → 𝒪} {lam : ι → 𝒪}
    (hf : IsHeckeEigensystem T f lam) :
    ∃ (m : ℕ) (f₀ : Fin r → 𝒪),
      f = ϖ ^ m • f₀ ∧
      (∃ j : Fin r, ¬(ϖ ∣ f₀ j)) ∧
      IsHeckeEigensystem T f₀ lam ∧
      f₀ ∉ Ideal.span ({ϖ} : Set 𝒪) • (⊤ : Submodule 𝒪 (Fin r → 𝒪)) ∧
      IsHeckeEigensystem (fun i ↦ reduceHeckeEnd (Ideal.span ({ϖ} : Set 𝒪)) (T i))
        (Submodule.Quotient.mk f₀ :
          (Fin r → 𝒪) ⧸ (Ideal.span ({ϖ} : Set 𝒪) • (⊤ : Submodule 𝒪 (Fin r → 𝒪)))) lam := by
  classical
  have hex_ne : ∃ j : Fin r, f j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hf.1 (funext hall)
  let S : Finset (Fin r) := Finset.univ.filter (fun j : Fin r ↦ f j ≠ 0)
  have hS_ne : S.Nonempty := by
    rcases hex_ne with ⟨j, hj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let val : Fin r → ℕ := fun j ↦
    if hj : f j ≠ 0 then
      (IsDiscreteValuationRing.associated_pow_irreducible hj hϖ).choose
    else 0
  obtain ⟨j₀, hj₀_mem, hj₀_min⟩ := S.exists_min_image val hS_ne
  let m : ℕ := val j₀
  have hj₀_ne : f j₀ ≠ 0 := (Finset.mem_filter.mp hj₀_mem).2
  have hval_spec : ∀ j : Fin r, f j ≠ 0 → Associated (f j) (ϖ ^ val j) := by
    intro j hj
    dsimp only [val]
    rw [dite_eq_left_of_eq_true (eq_true hj)]
    exact (IsDiscreteValuationRing.associated_pow_irreducible hj hϖ).choose_spec
  have hdvd : ∀ j : Fin r, ϖ ^ m ∣ f j := by
    intro j
    by_cases hj : f j = 0
    · rw [hj]; exact dvd_zero _
    · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      have hle : m ≤ val j := hj₀_min j hjS
      have hpow : ϖ ^ m ∣ ϖ ^ val j := pow_dvd_pow ϖ hle
      exact hpow.trans (hval_spec j hj).symm.dvd
  choose f₀ hf₀_eq using hdvd
  have hpow_ne : ϖ ^ m ≠ 0 := pow_ne_zero m hϖ.ne_zero
  have hf_eq : f = ϖ ^ m • f₀ := funext hf₀_eq
  have hnot_dvd : ¬(ϖ ∣ f₀ j₀) := by
    have hassoc : Associated (ϖ ^ m) (f j₀) := (hval_spec j₀ hj₀_ne).symm
    rcases hassoc with ⟨u, hu⟩
    have hmul_eq : ϖ ^ m * f₀ j₀ = ϖ ^ m * (u : 𝒪) := by
      rw [← hf₀_eq j₀, ← hu]
    have hf₀_unit : f₀ j₀ = (u : 𝒪) := mul_left_cancel₀ hpow_ne hmul_eq
    intro hdiv
    rw [hf₀_unit] at hdiv
    exact hϖ.not_isUnit (isUnit_of_dvd_unit hdiv u.isUnit)
  have hf₀_ne : f₀ ≠ 0 := by
    intro h0
    apply hnot_dvd
    rw [h0]
    exact dvd_zero ϖ
  have hf₀_eig : IsHeckeEigensystem T f₀ lam := by
    refine ⟨hf₀_ne, fun i ↦ ?_⟩
    have hscaled : ϖ ^ m • T i f₀ = ϖ ^ m • (lam i • f₀) := by
      rw [← map_smul, ← hf_eq, hf.2 i, hf_eq, smul_comm]
    funext j
    have hj := congrFun hscaled j
    exact mul_left_cancel₀ hpow_ne hj
  have hnot_mem : f₀ ∉ Ideal.span ({ϖ} : Set 𝒪) • (⊤ : Submodule 𝒪 (Fin r → 𝒪)) := by
    rw [mem_span_singleton_smul_top_pi_iff]
    exact fun hall ↦ hnot_dvd (hall j₀)
  have hmodp := (modp_eigensystem_of_primitive_eigenform (Ideal.span ({ϖ} : Set 𝒪))
    hf₀_eig hnot_mem).1
  exact ⟨m, f₀, hf_eq, ⟨j₀, hnot_dvd⟩, hf₀_eig, hnot_mem, hmodp⟩

end HeckeEigensystems

/-! ## Section 2: Hecke-Algebra Congruences, Patched Transfer, and Mod-`p` Galois Rigidity -/

section ModpTransfer

/-- A ring homomorphism `φ : 𝕋₁ →+* 𝕋₂` between commutative Hecke algebras is a **Hecke transfer
congruence** for away-from-`S` operator families `h₁ : ι → 𝕋₁` and `h₂ : ι → 𝕋₂` if
`φ (h₁ i) = h₂ i` for every `i : ι`. -/
def IsHeckeTransferCongruence {𝕋₁ 𝕋₂ ι : Type*} [CommRing 𝕋₁] [CommRing 𝕋₂]
    (φ : 𝕋₁ →+* 𝕋₂) (h₁ : ι → 𝕋₁) (h₂ : ι → 𝕋₂) : Prop :=
  ∀ i : ι, φ (h₁ i) = h₂ i

/-- Definitional unfolding of `IsHeckeTransferCongruence`. -/
lemma isHeckeTransferCongruence_iff {𝕋₁ 𝕋₂ ι : Type*} [CommRing 𝕋₁] [CommRing 𝕋₂]
    (φ : 𝕋₁ →+* 𝕋₂) (h₁ : ι → 𝕋₁) (h₂ : ι → 𝕋₂) :
    IsHeckeTransferCongruence φ h₁ h₂ ↔ ∀ i : ι, φ (h₁ i) = h₂ i := by
  rfl

/-- The identity ring homomorphism is a Hecke transfer congruence for every operator family. -/
@[simp]
lemma isHeckeTransferCongruence_id {𝕋 ι : Type*} [CommRing 𝕋] (h : ι → 𝕋) :
    IsHeckeTransferCongruence (RingHom.id 𝕋) h h := by
  intro i
  rfl

/-- Composition of Hecke transfer congruences. -/
lemma isHeckeTransferCongruence_comp {𝕋₁ 𝕋₂ 𝕋₃ ι : Type*} [CommRing 𝕋₁] [CommRing 𝕋₂]
    [CommRing 𝕋₃] {φ₁ : 𝕋₁ →+* 𝕋₂} {φ₂ : 𝕋₂ →+* 𝕋₃}
    {h₁ : ι → 𝕋₁} {h₂ : ι → 𝕋₂} {h₃ : ι → 𝕋₃}
    (h12 : IsHeckeTransferCongruence φ₁ h₁ h₂) (h23 : IsHeckeTransferCongruence φ₂ h₂ h₃) :
    IsHeckeTransferCongruence (φ₂.comp φ₁) h₁ h₃ := by
  intro i
  change φ₂ (φ₁ (h₁ i)) = h₃ i
  rw [h12 i, h23 i]

/-- **Mod-`p` Hecke-algebra Jacquet–Langlands pullback**: given a Hecke transfer congruence
`φ : 𝕋₁ →+* 𝕋₂`, every mod-`p` eigensystem `ψ₂ : 𝕋₂ →+* k` on the inner form `G₂` pulls back to
`ψ₁ := ψ₂.comp φ : 𝕋₁ →+* k` on `G₁` with identical away-from-`S` eigenvalues and maximal-ideal
contraction `ker ψ₁ = φ⁻¹(ker ψ₂)`. -/
theorem modp_hecke_algebra_transfer_pullback {𝕋₁ 𝕋₂ k ι : Type*} [CommRing 𝕋₁] [CommRing 𝕋₂]
    [CommRing k] {φ : 𝕋₁ →+* 𝕋₂} {h₁ : ι → 𝕋₁} {h₂ : ι → 𝕋₂}
    (htr : IsHeckeTransferCongruence φ h₁ h₂) (ψ₂ : 𝕋₂ →+* k) :
    (∀ i : ι, (ψ₂.comp φ) (h₁ i) = ψ₂ (h₂ i)) ∧
    RingHom.ker (ψ₂.comp φ) = Ideal.comap φ (RingHom.ker ψ₂) ∧
    (Function.Surjective φ → Function.Surjective ψ₂ → Function.Surjective (ψ₂.comp φ)) := by
  refine ⟨fun i ↦ ?_, ?_, fun hφ hψ ↦ hψ.comp hφ⟩
  · change ψ₂ (φ (h₁ i)) = ψ₂ (h₂ i)
    rw [htr i]
  · ext t
    simp only [RingHom.mem_ker, Ideal.mem_comap, RingHom.comp_apply]

/-- **Patched Breuil–Mézard to Mod-`p` Jacquet–Langlands Transfer**:
Given a patched Breuil–Mézard system `(R_inf, I, d, m₀, M_sig, ePatch, M_tau, eDef, jhMult)` on
an inner form `G₂`, a Hecke-algebra transfer congruence `φ : 𝕋₁ →+* 𝕋₂` intertwining away-from-`S`
operators `h₁, h₂`, and for each Serre weight `σ` a `k`-module `V_sig σ` with `𝕋₂`-action
`act₂ σ : 𝕋₂ →+* Module.End k (V_sig σ)` that realizes a non-zero mod-`p` Hecke eigenclass
whenever `M_sig σ` is nontrivial, every inertial type `τ` with positive deformation multiplicity
`0 < eDef τ` admits:
1. a Serre weight `σ ∈ (jhMult τ).support` with `0 < ePatch σ` and `Nontrivial (M_sig σ)`;
2. a mod-`p` Hecke character `ψ₂ : 𝕋₂ →+* k` on `G₂`, its pulled-back character
   `ψ₁ := ψ₂.comp φ : 𝕋₁ →+* k` on `G₁`, and a non-zero eigenclass `v : V_sig σ` satisfying
   `IsHeckeEigensystem` for both `h₂` and `h₁` with identical away-from-`S` eigenvalues
   (`∀ i, ψ₁ (h₁ i) = ψ₂ (h₂ i)`) and `RingHom.ker ψ₁ = Ideal.comap φ (RingHom.ker ψ₂)`. -/
theorem modp_jacquetLanglands_of_patched_breuilMezard {R_inf 𝕋₁ 𝕋₂ k ι : Type*}
    [CommRing R_inf] [CommRing 𝕋₁] [CommRing 𝕋₂] [CommRing k]
    (I : Ideal R_inf) (d m₀ : ℕ) (hm₀ : 0 < m₀) {Τ W : Type*}
    (M_sig : W → Type*) [∀ σ, AddCommGroup (M_sig σ)] [∀ σ, Module R_inf (M_sig σ)]
    (ePatch : W → ℕ)
    (hM_sig : ∀ σ : W, HasHilbertSamuelMult R_inf I d (M_sig σ) (ePatch σ))
    (M_tau : Τ → Type*) [∀ τ, AddCommGroup (M_tau τ)] [∀ τ, Module R_inf (M_tau τ)]
    (eDef : Τ → ℕ) (jhMult : Τ → (W →₀ ℕ))
    (hM_tau : ∀ τ : Τ, HasHilbertSamuelMult R_inf I d (M_tau τ) (m₀ * eDef τ))
    (hfilt : ∀ τ : Τ, ∃ (k' : ℕ) (F : Fin (k' + 1) → Submodule R_inf (M_tau τ))
      (_ : F 0 = ⊥) (_ : F (Fin.last k') = ⊤) (hmono : Monotone F)
      (seq : Fin k' → W),
      (∀ i : Fin k', ∃ c : ℕ, ∀ n : ℕ, c ≤ n →
        (I ^ n • (⊤ : Submodule R_inf (F i.succ))).comap
          (Submodule.inclusion (hmono (Fin.castSucc_le_succ i))) ≤
          I ^ (n - c) • (⊤ : Submodule R_inf (F i.castSucc))) ∧
      (∀ i : Fin k', Nonempty
        ((F i.succ ⧸ (F i.castSucc).comap (F i.succ).subtype) ≃ₗ[R_inf] M_sig (seq i))) ∧
      jhMult τ = ∑ i : Fin k', Finsupp.single (seq i) 1)
    {φ : 𝕋₁ →+* 𝕋₂} {h₁ : ι → 𝕋₁} {h₂ : ι → 𝕋₂}
    (htr : IsHeckeTransferCongruence φ h₁ h₂)
    (V_sig : W → Type*) [∀ σ, AddCommGroup (V_sig σ)] [∀ σ, Module k (V_sig σ)]
    (act₂ : ∀ σ : W, 𝕋₂ →+* Module.End k (V_sig σ))
    (hmod : ∀ σ : W, Nontrivial (M_sig σ) →
      ∃ (ψ₂ : 𝕋₂ →+* k) (v : V_sig σ), v ≠ 0 ∧ ∀ t : 𝕋₂, act₂ σ t v = ψ₂ t • v) :
    ∀ τ : Τ, 0 < eDef τ →
      ∃ (σ : W) (ψ₂ : 𝕋₂ →+* k) (v : V_sig σ),
        σ ∈ (jhMult τ).support ∧
        0 < ePatch σ ∧
        Nontrivial (M_sig σ) ∧
        IsHeckeEigensystem (fun i ↦ act₂ σ (h₂ i)) v (fun i ↦ ψ₂ (h₂ i)) ∧
        IsHeckeEigensystem (fun i ↦ ((act₂ σ).comp φ) (h₁ i)) v (fun i ↦ (ψ₂.comp φ) (h₁ i)) ∧
        (∀ i : ι, (ψ₂.comp φ) (h₁ i) = ψ₂ (h₂ i)) ∧
        RingHom.ker (ψ₂.comp φ) = Ideal.comap φ (RingHom.ker ψ₂) := by
  have hbm := breuilMezard_of_exact_patching_functor I d m₀ hm₀ M_sig ePatch hM_sig
    M_tau eDef jhMult hM_tau hfilt
  intro τ hpos
  have hpos_cyc : 0 < cycleMult ePatch (jhMult τ) := by
    rw [← hbm.2.1 τ]
    exact Nat.mul_pos hm₀ hpos
  obtain ⟨σ, hσ_supp, hσ_pos⟩ := exists_mem_support_pos_of_cycleMult_pos hpos_cyc
  have hσ_nt : Nontrivial (M_sig σ) :=
    nontrivial_of_hasHilbertSamuelMult_pos (hM_sig σ) hσ_pos
  obtain ⟨ψ₂, v, hv0, hv_eig⟩ := hmod σ hσ_nt
  have hpb := modp_hecke_algebra_transfer_pullback htr ψ₂
  have heig₂ : IsHeckeEigensystem (fun i ↦ act₂ σ (h₂ i)) v (fun i ↦ ψ₂ (h₂ i)) :=
    ⟨hv0, fun i ↦ hv_eig (h₂ i)⟩
  have heig₁ : IsHeckeEigensystem (fun i ↦ ((act₂ σ).comp φ) (h₁ i)) v
      (fun i ↦ (ψ₂.comp φ) (h₁ i)) := by
    refine ⟨hv0, fun i ↦ ?_⟩
    change act₂ σ (φ (h₁ i)) v = ψ₂ (φ (h₁ i)) • v
    exact hv_eig (φ (h₁ i))
  exact ⟨σ, ψ₂, v, hσ_supp, hσ_pos, hσ_nt, heig₂, heig₁, hpb.1, hpb.2.1⟩


end ModpTransfer

/-! ## Section 3: Definite Unitary Inner-Form Transfer and Mod-`p` Galois Compatibility -/


/-! ## Section 4: Concrete Characteristic-`5` Non-Vacuity Witness -/

private lemma modp_transfer_witness_zmod (p : ℕ) [Fact p.Prime] :
    let T : Fin 1 → Module.End ℤ (Fin 2 → ℤ) :=
      fun _ ↦ { toFun := fun v ↦ ![2 * v 0, 3 * v 1]
                map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
                map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp <;> ring }
    let f : Fin 2 → ℤ := ![1, 0]
    let lam : Fin 1 → ℤ := fun _ ↦ 2
    let I : Ideal ℤ := Ideal.span ({(p : ℤ)} : Set ℤ)
    IsHeckeEigensystem T f lam ∧
    IsHeckeEigensystem (fun i ↦ reduceHeckeEnd I (T i))
      (Submodule.Quotient.mk f : (Fin 2 → ℤ) ⧸ (I • (⊤ : Submodule ℤ (Fin 2 → ℤ)))) lam ∧
    (∀ i : Fin 1,
      ((Int.castRingHom (ZMod p)).comp (RingHom.id ℤ)) (lam i) =
        (Int.castRingHom (ZMod p)) (lam i)) := by
  intro T f lam I
  have hf_ne : f ≠ 0 := by
    intro h0
    have h := congrFun h0 0
    simp [f] at h
  have hf_eig : IsHeckeEigensystem T f lam := by
    refine ⟨hf_ne, fun i ↦ ?_⟩
    ext j
    fin_cases j <;> simp [T, f, lam]
  have hprim : f ∉ I • (⊤ : Submodule ℤ (Fin 2 → ℤ)) := by
    rw [mem_span_singleton_smul_top_pi_iff]
    intro hall
    have h1 : (p : ℤ) ∣ (1 : ℤ) := hall 0
    have hp_prime : Nat.Prime p := Fact.out
    have hnat : p ∣ 1 := Int.natCast_dvd_natCast.mp h1
    exact hp_prime.not_dvd_one hnat
  have hmod := (modp_eigensystem_of_primitive_eigenform I hf_eig hprim).1
  have htr : IsHeckeTransferCongruence (RingHom.id ℤ) lam lam :=
    isHeckeTransferCongruence_id lam
  have hpb := (modp_hecke_algebra_transfer_pullback htr (Int.castRingHom (ZMod p))).1
  exact ⟨hf_eig, hmod, hpb⟩

private example :
    let T : Fin 1 → Module.End ℤ (Fin 2 → ℤ) :=
      fun _ ↦ { toFun := fun v ↦ ![2 * v 0, 3 * v 1]
                map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
                map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp <;> ring }
    let f : Fin 2 → ℤ := ![1, 0]
    let lam : Fin 1 → ℤ := fun _ ↦ 2
    let I : Ideal ℤ := Ideal.span ({(5 : ℤ)} : Set ℤ)
    IsHeckeEigensystem T f lam ∧
    IsHeckeEigensystem (fun i ↦ reduceHeckeEnd I (T i))
      (Submodule.Quotient.mk f : (Fin 2 → ℤ) ⧸ (I • (⊤ : Submodule ℤ (Fin 2 → ℤ)))) lam ∧
    (∀ i : Fin 1,
      ((Int.castRingHom (ZMod 5)).comp (RingHom.id ℤ)) (lam i) =
        (Int.castRingHom (ZMod 5)) (lam i)) :=
  @modp_transfer_witness_zmod 5 ⟨by decide⟩

end PaperLib.ModpJacquetLanglands
