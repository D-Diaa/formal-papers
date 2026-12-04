module

public import PaperLib.Analysis.Spectral.HermiteCalculus.Interpolation
public import PaperLib.LinearAlgebra.Charpoly.Minpoly
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.LinearAlgebra.End.Aeval

/-!
# Lagrange–Hermite Spectral Projectors, Krylov Characterizations, and Adjoint Projectors

This module develops the algebraic and Hilbert-adjoint spectral projector calculus via
`PaperLib.Polynomial.lagrangeHermiteFactor` and cyclic Krylov minimal annihilating polynomials:

1. **Krylov minimal annihilating polynomials**: characterizes `minpoly K (A.restrict _)` on the
   cyclic Krylov subspace `A.krylovSubmodule b` as the unique monic generator of the
   $A$-annihilating ideal of $b$, dividing `minpoly K A`.
2. **Lagrange–Hermite spectral projectors `PaperLib.Module.End.hermiteSpectralProj`**: for any
   endomorphism $A \in \mathrm{End}_{\mathbb{C}}(V)$ of a finite-dimensional complex vector space,
   defines $E_\mu \coloneqq p_\mu(A)$ at each root $\mu$ of `minpoly ℂ A` (defaulting to `0` off
   the roots), proves idempotence, mutual orthogonality, partition of unity, centralizer
   commutation, complementary factorization of $I - E_\mu$, range/kernel identifications with
   `maxGenEigenspace` and `genEigenrange`, internal direct-sum decomposition, the Krylov support
   criterion $E_\mu b \ne 0 \iff m_b(\mu) = 0$, and the Krylov difference-quotient spanning
   formula for $\ker(A - \mu I)$.
3. **Adjoint spectral projectors on inner product spaces**: proves `minpoly ℂ A.adjoint =
   (minpoly ℂ A).map (starRingEnd ℂ)`, identifies `(hermiteSpectralProj A μ).adjoint` with
   `PaperLib.Module.End.hermiteSpectralProj A.adjoint (star μ)`, describes the kernels of $E_\mu^*$
   and $I - E_\mu^*$, and proves self-adjointness $E_\mu^* = E_\mu$ for normal operators.

## Main definitions

* `PaperLib.Module.End.hermiteSpectralProj`: Lagrange–Hermite primary spectral projector
  $E_\mu = p_\mu(A)$ attached to a root $\mu$ of `minpoly ℂ A`, defaulting to `0` off the roots.

## Main results

* `PaperLib.Module.End.coe_aeval_restrict_apply`,
  `PaperLib.Module.End.aeval_minpoly_restrict_krylovSubmodule_apply`,
  `PaperLib.Module.End.minpoly_restrict_krylovSubmodule_dvd_iff`,
  `PaperLib.Module.End.minpoly_restrict_krylovSubmodule_dvd_minpoly`: minimal annihilating
  polynomial of cyclic Krylov subspaces.
* `PaperLib.Module.End.hermiteSpectralProj_def`,
  `PaperLib.Module.End.hermiteSpectralProj_eq`,
  `PaperLib.Module.End.hermiteSpectralProj_of_not_isRoot`,
  `PaperLib.Module.End.hermiteSpectralProj_eq_aeval_hermiteInterpolant`,
  `PaperLib.Module.End.pow_rootMultiplicity_mul_hermiteSpectralProj`,
  `PaperLib.Module.End.hermiteSpectralProj_mul_pow_rootMultiplicity`,
  `PaperLib.Module.End.hermiteSpectralProj_mul_self`,
  `PaperLib.Module.End.isIdempotentElem_hermiteSpectralProj`,
  `PaperLib.Module.End.hermiteSpectralProj_mul_of_ne`,
  `PaperLib.Module.End.sum_hermiteSpectralProj`,
  `PaperLib.Module.End.commute_hermiteSpectralProj_of_commute`,
  `PaperLib.Module.End.one_sub_hermiteSpectralProj_eq`,
  `PaperLib.Module.End.ker_one_sub_hermiteSpectralProj_eq_range`,
  `PaperLib.Module.End.range_hermiteSpectralProj`,
  `PaperLib.Module.End.ker_one_sub_hermiteSpectralProj`,
  `PaperLib.Module.End.ker_hermiteSpectralProj`,
  `PaperLib.Module.End.ker_hermiteSpectralProj_eq_genEigenrange`,
  `PaperLib.Module.End.directSum_isInternal_maxGenEigenspace`,
  `PaperLib.Module.End.hermiteSpectralProj_apply_ne_zero_iff`,
  `PaperLib.Module.End.eigenspace_sdiff_zero_eq_image_diffQuot`,
  `PaperLib.Module.End.eigenspace_eq_span_diffQuot`: algebraic projector identities, generalized
  eigenspace decompositions, and Krylov difference-quotient characterizations.
* `PaperLib.Module.End.adjoint_aeval`, `PaperLib.Module.End.minpoly_adjoint`,
  `PaperLib.Module.End.isRoot_minpoly_adjoint_iff`,
  `PaperLib.Module.End.rootMultiplicity_minpoly_adjoint`,
  `PaperLib.Module.End.adjoint_hermiteSpectralProj`,
  `PaperLib.Module.End.sum_adjoint_hermiteSpectralProj`,
  `PaperLib.Module.End.ker_one_sub_adjoint_hermiteSpectralProj`,
  `PaperLib.Module.End.ker_adjoint_hermiteSpectralProj`,
  `PaperLib.Module.End.adjoint_hermiteSpectralProj_eq_of_isStarNormal`: Hilbert-space adjoint
  spectral projectors and self-adjointness for normal operators.

## References

* R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press, 1991,
  ISBN 978-0-521-30587-7, DOI 10.1017/cbo9780511840371.
* M. Crouzeix, *Bounds for Analytical Functions of Matrices*, Integral Equations and Operator
  Theory 48(4) (2004), 461–477, DOI 10.1007/s00020-002-1188-6.
* N. J. Higham, *Functions of Matrices: Theory and Computation*, SIAM, 2008,
  ISBN 978-0-89871-646-7, DOI 10.1137/1.9780898717778.
* J. B. Conway, *A Course in Functional Analysis*, Graduate Texts in Mathematics, Springer, 1985,
  ISBN 978-1-4757-3830-8, DOI 10.1007/978-1-4757-3828-5.
-/

public section

open Polynomial PaperLib.Polynomial
open Module (End)
open Module.End

namespace PaperLib.Module.End

/-! ### Krylov minimal annihilating polynomials -/

section KrylovMinpoly

/-- Coercing `Polynomial.aeval (A.restrict hW) p x` from an `A`-invariant submodule `W` into `M`
gives `Polynomial.aeval A p x`. -/
theorem coe_aeval_restrict_apply {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (A : End R M) {W : Submodule R M} (hW : W ∈ A.invtSubmodule) (p : R[X]) (x : W) :
    ((aeval (A.restrict hW) p x : W) : M) = aeval A p (x : M) := by
  have hcomm : A ∘ₗ W.subtype = W.subtype ∘ₗ A.restrict hW := by
    ext y
    rfl
  have heq := LinearMap.congr_fun
    (aeval_map_comp_of_comp_eq (σ := RingHom.id R) hcomm p) x
  simpa only [LinearMap.comp_apply, Submodule.coe_subtype, Polynomial.map_id] using heq.symm

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The minimal polynomial of `A.restrict (A.krylovSubmodule_mem_invtSubmodule b)` annihilates
`b` under `A`. -/
theorem aeval_minpoly_restrict_krylovSubmodule_apply (A : End K V) (b : V) :
    aeval A (minpoly K (A.restrict (A.krylovSubmodule_mem_invtSubmodule b))) b = 0 := by
  let b₀ : A.krylovSubmodule b := ⟨b, A.mem_krylovSubmodule_self b⟩
  have h0 := LinearMap.congr_fun
    (minpoly.aeval K (A.restrict (A.krylovSubmodule_mem_invtSubmodule b))) b₀
  have hcoe := congrArg Subtype.val h0
  rw [coe_aeval_restrict_apply A (A.krylovSubmodule_mem_invtSubmodule b)] at hcoe
  simpa only [LinearMap.zero_apply, Submodule.coe_zero] using hcoe

/-- A polynomial `p : K[X]` is divisible by the minimal polynomial of `A|_{K_A(b)}` if and only
if `aeval A p b = 0`. -/
theorem minpoly_restrict_krylovSubmodule_dvd_iff (A : End K V) (b : V) (p : K[X]) :
    minpoly K (A.restrict (A.krylovSubmodule_mem_invtSubmodule b)) ∣ p ↔ aeval A p b = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    have hcomm : Commute (aeval A (minpoly K (A.restrict (A.krylovSubmodule_mem_invtSubmodule b))))
        (aeval A q) := by
      rw [Commute, SemiconjBy, ← map_mul, mul_comm, map_mul]
    rw [map_mul, hcomm.eq, mul_apply_eq_comp,
      aeval_minpoly_restrict_krylovSubmodule_apply, map_zero]
  · intro hp
    refine minpoly.dvd K (A.restrict (A.krylovSubmodule_mem_invtSubmodule b)) ?_
    ext ⟨x, hx⟩
    obtain ⟨r, rfl⟩ := mem_krylovSubmodule_iff_exists_aeval.mp hx
    have hcomm : Commute (aeval A p) (aeval A r) := by
      rw [Commute, SemiconjBy, ← map_mul, mul_comm, map_mul]
    have heq := coe_aeval_restrict_apply A (A.krylovSubmodule_mem_invtSubmodule b) p
      ⟨aeval A r b, hx⟩
    rw [← mul_apply_eq_comp, hcomm.eq, mul_apply_eq_comp, hp, map_zero] at heq
    simpa only [LinearMap.zero_apply, Submodule.coe_zero] using heq

/-- The minimal polynomial of `A|_{K_A(b)}` divides `minpoly K A`. -/
theorem minpoly_restrict_krylovSubmodule_dvd_minpoly (A : End K V) (b : V) :
    minpoly K (A.restrict (A.krylovSubmodule_mem_invtSubmodule b)) ∣ minpoly K A :=
  (minpoly_restrict_krylovSubmodule_dvd_iff A b (minpoly K A)).mpr
    (by rw [minpoly.aeval, LinearMap.zero_apply])

end KrylovMinpoly

/-! ### Lagrange–Hermite spectral projectors and algebraic properties -/

section HermiteSpectralProj

section Defs

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The Lagrange–Hermite primary spectral projector `E_μ = p_μ(A)` attached to a root `μ` of
`minpoly ℂ A`, defaulting to `0` when `μ` is not a root. -/
noncomputable def hermiteSpectralProj (A : End ℂ V) (μ : ℂ) : End ℂ V := by
  classical
  let s := (minpoly ℂ A).roots.toFinset
  exact if μ ∈ s then
    aeval A
      (lagrangeHermiteFactor s (minpoly ℂ A).rootMultiplicity μ *
        ∏ ν ∈ s.erase μ, (X - C ν) ^ (minpoly ℂ A).rootMultiplicity ν)
  else 0

/-- Definitional unfolding of `PaperLib.Module.End.hermiteSpectralProj`. -/
theorem hermiteSpectralProj_def (A : End ℂ V) (μ : ℂ) :
    hermiteSpectralProj A μ =
      (let dec := Classical.decEq ℂ
      let s := @Multiset.toFinset ℂ dec (minpoly ℂ A).roots
      if μ ∈ s then
        aeval A
          (lagrangeHermiteFactor s (minpoly ℂ A).rootMultiplicity μ *
            ∏ ν ∈ @Finset.erase ℂ dec s μ,
              (X - C ν) ^ (minpoly ℂ A).rootMultiplicity ν)
      else 0) := by
  rw [hermiteSpectralProj]

/-- Unfolding of `PaperLib.Module.End.hermiteSpectralProj` using any `[DecidableEq ℂ]` instance. -/
theorem hermiteSpectralProj_eq [DecidableEq ℂ] (A : End ℂ V) (μ : ℂ) :
    hermiteSpectralProj A μ =
      if μ ∈ (minpoly ℂ A).roots.toFinset then
        aeval A
          (lagrangeHermiteFactor (minpoly ℂ A).roots.toFinset (minpoly ℂ A).rootMultiplicity μ *
            ∏ ν ∈ (minpoly ℂ A).roots.toFinset.erase μ,
              (X - C ν) ^ (minpoly ℂ A).rootMultiplicity ν)
      else 0 := by
  have hdec : Classical.decEq ℂ = ‹DecidableEq ℂ› :=
    funext fun a ↦ funext fun b ↦ Subsingleton.elim _ _
  rw [hermiteSpectralProj_def]
  dsimp only
  rw [hdec]

end Defs

section Algebraic

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

private lemma minpoly_ne_zero_complex (A : End ℂ V) : minpoly ℂ A ≠ 0 :=
  minpoly.ne_zero (LinearMap.isIntegral A)

private lemma mem_roots_toFinset_iff_isRoot [DecidableEq ℂ] (A : End ℂ V) (μ : ℂ) :
    μ ∈ (minpoly ℂ A).roots.toFinset ↔ (minpoly ℂ A).IsRoot μ := by
  rw [Multiset.mem_toFinset, mem_roots (minpoly_ne_zero_complex A)]

private lemma prod_roots_minpoly_eq [DecidableEq ℂ] (A : End ℂ V) :
    ∏ ν ∈ (minpoly ℂ A).roots.toFinset, (X - C ν) ^ (minpoly ℂ A).rootMultiplicity ν =
      minpoly ℂ A := by
  have hm := minpoly.monic (LinearMap.isIntegral A)
  have hs : (minpoly ℂ A).Splits := IsAlgClosed.splits (minpoly ℂ A)
  conv_rhs => rw [hs.eq_prod_roots_of_monic hm]
  rw [Finset.prod_multiset_map_count]
  exact Finset.prod_congr rfl fun ν _ ↦ by rw [count_roots]

/-- Outside the roots of `minpoly ℂ A`, `hermiteSpectralProj A μ` is `0`. -/
@[grind =]
theorem hermiteSpectralProj_of_not_isRoot {A : End ℂ V} {μ : ℂ}
    (hμ : ¬ (minpoly ℂ A).IsRoot μ) : hermiteSpectralProj A μ = 0 := by
  classical
  rw [hermiteSpectralProj_eq, ite_eq_right]
  intro hmem
  exact False.elim (hμ ((mem_roots_toFinset_iff_isRoot A μ).mp hmem))

/-- When `(minpoly ℂ A).IsRoot μ`, `hermiteSpectralProj A μ` equals the evaluation of the
Hermite interpolant modulo `minpoly ℂ A` taking value `1` at `μ`, `0` at all other roots, and `0`
on all higher derivatives. -/
theorem hermiteSpectralProj_eq_aeval_hermiteInterpolant (A : End ℂ V) {μ : ℂ}
    (hμ : (minpoly ℂ A).IsRoot μ) :
    hermiteSpectralProj A μ =
      aeval A (hermiteInterpolant (minpoly ℂ A) (fun ν k ↦ if ν = μ ∧ k = 0 then 1 else 0)) := by
  classical
  have hmem := (mem_roots_toFinset_iff_isRoot A μ).mpr hμ
  simp only [hermiteSpectralProj_eq, hmem, ↓reduceIte]
  rw [lagrangeHermiteFactor_mul_prod_erase_eq_hermiteInterpolant _ _ hmem, prod_roots_minpoly_eq A]

/-- `(A - μ • 1) ^ (minpoly ℂ A).rootMultiplicity μ * hermiteSpectralProj A μ = 0`. -/
theorem pow_rootMultiplicity_mul_hermiteSpectralProj (A : End ℂ V) (μ : ℂ) :
    (A - μ • (1 : End ℂ V)) ^ (minpoly ℂ A).rootMultiplicity μ * hermiteSpectralProj A μ = 0 := by
  classical
  by_cases hμ : (minpoly ℂ A).IsRoot μ
  · have hmem : μ ∈ (minpoly ℂ A).roots.toFinset :=
      (mem_roots_toFinset_iff_isRoot A μ).mpr hμ
    simp only [hermiteSpectralProj_eq, hmem, ↓reduceIte]
    have hX : aeval A (X - C μ) = A - μ • (1 : End ℂ V) := by
      simp [Algebra.algebraMap_eq_smul_one]
    rw [← hX, ← map_pow, ← map_mul]
    have hmul : (X - C μ) ^ (minpoly ℂ A).rootMultiplicity μ *
          ∏ ν ∈ (minpoly ℂ A).roots.toFinset.erase μ,
            (X - C ν) ^ (minpoly ℂ A).rootMultiplicity ν = minpoly ℂ A := by
      rw [Finset.mul_prod_erase (minpoly ℂ A).roots.toFinset
        (fun ν ↦ (X - C ν) ^ (minpoly ℂ A).rootMultiplicity ν) hmem, prod_roots_minpoly_eq A]
    have hpoly :
        (X - C μ) ^ (minpoly ℂ A).rootMultiplicity μ *
            (lagrangeHermiteFactor (minpoly ℂ A).roots.toFinset (minpoly ℂ A).rootMultiplicity μ *
              ∏ ν ∈ (minpoly ℂ A).roots.toFinset.erase μ,
                (X - C ν) ^ (minpoly ℂ A).rootMultiplicity ν) =
          lagrangeHermiteFactor (minpoly ℂ A).roots.toFinset (minpoly ℂ A).rootMultiplicity μ *
            minpoly ℂ A := by
      calc
        (X - C μ) ^ (minpoly ℂ A).rootMultiplicity μ *
            (lagrangeHermiteFactor (minpoly ℂ A).roots.toFinset (minpoly ℂ A).rootMultiplicity μ *
              ∏ ν ∈ (minpoly ℂ A).roots.toFinset.erase μ,
                (X - C ν) ^ (minpoly ℂ A).rootMultiplicity ν)
          = lagrangeHermiteFactor (minpoly ℂ A).roots.toFinset (minpoly ℂ A).rootMultiplicity μ *
              ((X - C μ) ^ (minpoly ℂ A).rootMultiplicity μ *
                ∏ ν ∈ (minpoly ℂ A).roots.toFinset.erase μ,
                  (X - C ν) ^ (minpoly ℂ A).rootMultiplicity ν) := by ring
        _ = lagrangeHermiteFactor (minpoly ℂ A).roots.toFinset (minpoly ℂ A).rootMultiplicity μ *
              minpoly ℂ A := by rw [hmul]
    rw [hpoly, map_mul, minpoly.aeval, mul_zero]
  · rw [hermiteSpectralProj_of_not_isRoot hμ, mul_zero]

/-- `hermiteSpectralProj A μ * (A - μ • 1) ^ (minpoly ℂ A).rootMultiplicity μ = 0`. -/
theorem hermiteSpectralProj_mul_pow_rootMultiplicity (A : End ℂ V) (μ : ℂ) :
    hermiteSpectralProj A μ * (A - μ • (1 : End ℂ V)) ^ (minpoly ℂ A).rootMultiplicity μ = 0 := by
  have hcomm : Commute (hermiteSpectralProj A μ)
      ((A - μ • (1 : End ℂ V)) ^ (minpoly ℂ A).rootMultiplicity μ) := by
    classical
    by_cases hμ : (minpoly ℂ A).IsRoot μ
    · have hmem := (mem_roots_toFinset_iff_isRoot A μ).mpr hμ
      simp only [hermiteSpectralProj_eq, hmem, ↓reduceIte]
      have hX : (A - μ • (1 : End ℂ V)) ^ (minpoly ℂ A).rootMultiplicity μ =
          aeval A ((X - C μ) ^ (minpoly ℂ A).rootMultiplicity μ) := by
        simp [Algebra.algebraMap_eq_smul_one]
      rw [hX, Commute, SemiconjBy, ← map_mul, mul_comm, map_mul]
    · rw [hermiteSpectralProj_of_not_isRoot hμ]
      exact Commute.zero_left _
  rw [hcomm.eq, pow_rootMultiplicity_mul_hermiteSpectralProj]

/-- Every Lagrange–Hermite spectral projector `hermiteSpectralProj A μ` is idempotent. -/
@[simp, grind =]
theorem hermiteSpectralProj_mul_self (A : End ℂ V) (μ : ℂ) :
    hermiteSpectralProj A μ * hermiteSpectralProj A μ = hermiteSpectralProj A μ := by
  classical
  by_cases hμ : (minpoly ℂ A).IsRoot μ
  · have hmem : μ ∈ (minpoly ℂ A).roots.toFinset :=
      (mem_roots_toFinset_iff_isRoot A μ).mpr hμ
    let s := (minpoly ℂ A).roots.toFinset
    let n := (minpoly ℂ A).rootMultiplicity
    let p := lagrangeHermiteFactor s n μ * ∏ ν ∈ s.erase μ, (X - C ν) ^ n ν
    have hdvd : minpoly ℂ A ∣ p ^ 2 - p := by
      rw [← prod_roots_minpoly_eq A]
      exact prod_dvd_sq_sub_lagrangeHermiteFactor_mul_prod_erase s n hmem
    have h0 : aeval A (p ^ 2 - p) = 0 :=
      aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (minpoly.aeval ℂ A)
    rw [map_sub, map_pow, sub_eq_zero, sq] at h0
    simpa only [hermiteSpectralProj_eq, hmem, ↓reduceIte, s, n, p] using h0
  · rw [hermiteSpectralProj_of_not_isRoot hμ, mul_zero]

/-- `IsIdempotentElem` form of `PaperLib.Module.End.hermiteSpectralProj_mul_self`. -/
theorem isIdempotentElem_hermiteSpectralProj (A : End ℂ V) (μ : ℂ) :
    IsIdempotentElem (hermiteSpectralProj A μ) :=
  hermiteSpectralProj_mul_self A μ

/-- Distinct Lagrange–Hermite spectral projectors are mutually orthogonal. -/
theorem hermiteSpectralProj_mul_of_ne (A : End ℂ V) {μ ν : ℂ} (hμν : μ ≠ ν) :
    hermiteSpectralProj A μ * hermiteSpectralProj A ν = 0 := by
  classical
  by_cases hμ : (minpoly ℂ A).IsRoot μ
  · by_cases hν : (minpoly ℂ A).IsRoot ν
    · have hmemμ := (mem_roots_toFinset_iff_isRoot A μ).mpr hμ
      have hmemν := (mem_roots_toFinset_iff_isRoot A ν).mpr hν
      let s := (minpoly ℂ A).roots.toFinset
      let n := (minpoly ℂ A).rootMultiplicity
      have hdvd : minpoly ℂ A ∣
          (lagrangeHermiteFactor s n μ * ∏ j ∈ s.erase μ, (X - C j) ^ n j) *
            (lagrangeHermiteFactor s n ν * ∏ j ∈ s.erase ν, (X - C j) ^ n j) := by
        rw [← prod_roots_minpoly_eq A]
        exact prod_dvd_lagrangeHermiteFactor_mul_prod_erase_mul s n hμν
      have h0 := aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (minpoly.aeval ℂ A)
      rw [map_mul] at h0
      simpa only [hermiteSpectralProj_eq, hmemμ, hmemν, ↓reduceIte, s, n] using h0
    · rw [hermiteSpectralProj_of_not_isRoot hν, mul_zero]
  · rw [hermiteSpectralProj_of_not_isRoot hμ, zero_mul]

/-- The Lagrange–Hermite spectral projectors sum to the identity `1 : Module.End ℂ V`. -/
theorem sum_hermiteSpectralProj [DecidableEq ℂ] (A : End ℂ V) :
    ∑ μ ∈ (minpoly ℂ A).roots.toFinset, hermiteSpectralProj A μ = 1 := by
  by_cases hV : Nontrivial V
  · have hdeg : 0 < (minpoly ℂ A).natDegree := LinearMap.natDegree_minpoly_pos A
    have hne_deg : (minpoly ℂ A).degree ≠ 0 := by
      rw [degree_eq_natDegree (minpoly_ne_zero_complex A)]
      exact_mod_cast hdeg.ne'
    have hroots_ne : (minpoly ℂ A).roots.toFinset.Nonempty := by
      obtain ⟨μ, hμ⟩ := (IsAlgClosed.splits (minpoly ℂ A)).exists_eval_eq_zero hne_deg
      exact ⟨μ, (mem_roots_toFinset_iff_isRoot A μ).mpr hμ⟩
    have hpos : ∀ μ ∈ (minpoly ℂ A).roots.toFinset, 0 < (minpoly ℂ A).rootMultiplicity μ :=
      fun μ hμ ↦ (rootMultiplicity_pos (minpoly_ne_zero_complex A)).mpr
        ((mem_roots_toFinset_iff_isRoot A μ).mp hμ)
    have haev := congrArg (aeval A) (sum_lagrangeHermiteFactor_mul_prod_erase hpos hroots_ne)
    rw [map_sum, map_one] at haev
    rw [← haev]
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    simp only [hermiteSpectralProj_eq, hμ, ↓reduceIte]
  · rw [not_nontrivial_iff_subsingleton] at hV
    exact Subsingleton.elim _ _

/-- Any endomorphism `g` commuting with `A` commutes with every `hermiteSpectralProj A μ`. -/
theorem commute_hermiteSpectralProj_of_commute {A g : End ℂ V} (h : Commute A g) (μ : ℂ) :
    Commute (hermiteSpectralProj A μ) g := by
  classical
  by_cases hμ : (minpoly ℂ A).IsRoot μ
  · have hmem := (mem_roots_toFinset_iff_isRoot A μ).mpr hμ
    simp only [hermiteSpectralProj_eq, hmem, ↓reduceIte]
    exact commute_aeval_left h _
  · rw [hermiteSpectralProj_of_not_isRoot hμ]
    exact Commute.zero_left g

/-- Explicit complementary factorization of `1 - hermiteSpectralProj A μ` by
`(A - μ • 1) ^ (minpoly ℂ A).rootMultiplicity μ`. -/
theorem one_sub_hermiteSpectralProj_eq [DecidableEq ℂ] (A : End ℂ V) {μ : ℂ}
    (hμ : (minpoly ℂ A).IsRoot μ) :
    1 - hermiteSpectralProj A μ =
      (aeval A
        (∑ k ∈ (minpoly ℂ A).roots.toFinset.erase μ,
          lagrangeHermiteFactor (minpoly ℂ A).roots.toFinset (minpoly ℂ A).rootMultiplicity k *
            ∏ j ∈ ((minpoly ℂ A).roots.toFinset.erase μ).erase k,
              (X - C j) ^ (minpoly ℂ A).rootMultiplicity j)) *
        (A - μ • (1 : End ℂ V)) ^ (minpoly ℂ A).rootMultiplicity μ := by
  have hmem := (mem_roots_toFinset_iff_isRoot A μ).mpr hμ
  have hpos : ∀ ν ∈ (minpoly ℂ A).roots.toFinset, 0 < (minpoly ℂ A).rootMultiplicity ν :=
    fun ν hν ↦ (rootMultiplicity_pos (minpoly_ne_zero_complex A)).mpr
      ((mem_roots_toFinset_iff_isRoot A ν).mp hν)
  have hpoly := one_sub_lagrangeHermiteFactor_mul_prod_erase_eq hpos hmem
  rw [mul_comm ((X - C μ) ^ (minpoly ℂ A).rootMultiplicity μ)] at hpoly
  have haev := congrArg (aeval A) hpoly
  rw [map_sub, map_one] at haev
  simp only [hermiteSpectralProj_eq, hmem, ↓reduceIte]
  rw [haev, map_mul]
  have hX : aeval A ((X - C μ) ^ (minpoly ℂ A).rootMultiplicity μ) =
      (A - μ • (1 : End ℂ V)) ^ (minpoly ℂ A).rootMultiplicity μ := by
    simp [Algebra.algebraMap_eq_smul_one]
  rw [hX]

/-- The kernel of `1 - hermiteSpectralProj A μ` equals
`LinearMap.range (hermiteSpectralProj A μ)`. -/
theorem ker_one_sub_hermiteSpectralProj_eq_range (A : End ℂ V) (μ : ℂ) :
    LinearMap.ker (1 - hermiteSpectralProj A μ) = LinearMap.range (hermiteSpectralProj A μ) := by
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at hx
    exact ⟨x, hx.symm⟩
  · rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, ← mul_apply_eq_comp,
      hermiteSpectralProj_mul_self, sub_self]

/-- The image of `hermiteSpectralProj A μ` equals the maximal generalized eigenspace
`A.maxGenEigenspace μ`. -/
theorem range_hermiteSpectralProj (A : End ℂ V) (μ : ℂ) :
    LinearMap.range (hermiteSpectralProj A μ) = A.maxGenEigenspace μ := by
  classical
  rw [A.maxGenEigenspace_eq_genEigenspace_rootMultiplicity_minpoly μ, genEigenspace_nat]
  by_cases hμ : (minpoly ℂ A).IsRoot μ
  · refine le_antisymm ?_ fun x hx ↦ ?_
    · rintro _ ⟨y, rfl⟩
      rw [LinearMap.mem_ker, ← mul_apply_eq_comp, pow_rootMultiplicity_mul_hermiteSpectralProj,
        LinearMap.zero_apply]
    · have hx0 : (1 - hermiteSpectralProj A μ) x = 0 := by
        rw [one_sub_hermiteSpectralProj_eq A hμ, mul_apply_eq_comp,
          LinearMap.mem_ker.mp hx, map_zero]
      rw [LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at hx0
      exact ⟨x, hx0.symm⟩
  · have hr0 : (minpoly ℂ A).rootMultiplicity μ = 0 := rootMultiplicity_eq_zero hμ
    rw [hermiteSpectralProj_of_not_isRoot hμ, hr0, pow_zero, _root_.Module.End.one_eq_id,
      LinearMap.ker_id, LinearMap.range_zero]

/-- The kernel of `1 - hermiteSpectralProj A μ` equals `A.maxGenEigenspace μ`. -/
theorem ker_one_sub_hermiteSpectralProj (A : End ℂ V) (μ : ℂ) :
    LinearMap.ker (1 - hermiteSpectralProj A μ) = A.maxGenEigenspace μ := by
  rw [ker_one_sub_hermiteSpectralProj_eq_range, range_hermiteSpectralProj]

/-- The kernel of `hermiteSpectralProj A μ` equals
`⨆ (ν : ℂ) (_ : ν ≠ μ), A.maxGenEigenspace ν`. -/
theorem ker_hermiteSpectralProj (A : End ℂ V) (μ : ℂ) :
    LinearMap.ker (hermiteSpectralProj A μ) = ⨆ (ν : ℂ) (_ : ν ≠ μ), A.maxGenEigenspace ν := by
  classical
  refine le_antisymm (fun x hx ↦ ?_) (iSup₂_le fun ν hν x hx ↦ ?_)
  · have hsum : ∑ ν ∈ (minpoly ℂ A).roots.toFinset, hermiteSpectralProj A ν x = x := by
      rw [← LinearMap.sum_apply, sum_hermiteSpectralProj, one_apply_eq_self]
    have hx_erase : ∑ ν ∈ (minpoly ℂ A).roots.toFinset.erase μ, hermiteSpectralProj A ν x = x := by
      by_cases hμ : μ ∈ (minpoly ℂ A).roots.toFinset
      · rw [← Finset.add_sum_erase _ _ hμ, LinearMap.mem_ker.mp hx, zero_add] at hsum
        exact hsum
      · rwa [Finset.erase_eq_self.mpr hμ]
    rw [← hx_erase]
    refine Submodule.sum_mem _ fun ν hν ↦ ?_
    refine Submodule.mem_iSup_of_mem ν (Submodule.mem_iSup_of_mem (Finset.ne_of_mem_erase hν) ?_)
    rw [← range_hermiteSpectralProj]
    exact LinearMap.mem_range_self _ x
  · rw [← range_hermiteSpectralProj] at hx
    obtain ⟨y, rfl⟩ := hx
    rw [LinearMap.mem_ker, ← mul_apply_eq_comp, hermiteSpectralProj_mul_of_ne A hν.symm,
      LinearMap.zero_apply]

/-- The kernel of `hermiteSpectralProj A μ` equals the stable generalized eigenrange
`A.genEigenrange μ ⊤`. -/
theorem ker_hermiteSpectralProj_eq_genEigenrange (A : End ℂ V) (μ : ℂ) :
    LinearMap.ker (hermiteSpectralProj A μ) = A.genEigenrange μ ⊤ := by
  have hcompl : IsCompl (A.maxGenEigenspace μ) (A.genEigenrange μ ⊤) :=
    A.isCompl_maxGenEigenspace_genEigenrange_top μ
  have hle : A.genEigenrange μ ⊤ ≤ LinearMap.ker (hermiteSpectralProj A μ) := by
    intro x hx
    have hx' := mem_genEigenrange.mp hx ((minpoly ℂ A).rootMultiplicity μ) le_top
    obtain ⟨y, rfl⟩ := hx'
    rw [LinearMap.mem_ker, ← mul_apply_eq_comp, hermiteSpectralProj_mul_pow_rootMultiplicity,
      LinearMap.zero_apply]
  have hdisj : Disjoint (A.maxGenEigenspace μ) (LinearMap.ker (hermiteSpectralProj A μ)) := by
    rw [← range_hermiteSpectralProj, Submodule.disjoint_def]
    rintro _ ⟨y, rfl⟩ hy
    rw [LinearMap.mem_ker, ← mul_apply_eq_comp, hermiteSpectralProj_mul_self] at hy
    exact hy
  refine le_antisymm (fun x hx ↦ ?_) hle
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp
    (hcompl.sup_eq_top ▸ Submodule.mem_top : x ∈ A.maxGenEigenspace μ ⊔ A.genEigenrange μ ⊤)
  have hu_ker : u ∈ LinearMap.ker (hermiteSpectralProj A μ) := by
    have hsub := Submodule.sub_mem _ hx (hle hv)
    simpa only [add_sub_cancel_right] using hsub
  have hu0 : u = 0 := Submodule.disjoint_def.mp hdisj u hu hu_ker
  rwa [hu0, zero_add]

/-- Internal direct-sum decomposition of `V` into the maximal generalized eigenspaces of `A`. -/
theorem directSum_isInternal_maxGenEigenspace [DecidableEq ℂ] (A : End ℂ V) :
    DirectSum.IsInternal (fun μ : (minpoly ℂ A).roots.toFinset ↦ A.maxGenEigenspace μ.1) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  have hsep : ∀ μ ∈ (minpoly ℂ A).roots.toFinset,
      ∀ ν ∈ (minpoly ℂ A).roots.toFinset, μ ≠ ν → IsUnit (μ - ν) :=
    fun _ _ _ _ hne ↦ (sub_ne_zero.mpr hne).isUnit
  have h0 : aeval A (∏ ν ∈ (minpoly ℂ A).roots.toFinset,
      (X - C ν) ^ (minpoly ℂ A).rootMultiplicity ν) = 0 := by
    rw [prod_roots_minpoly_eq A, minpoly.aeval]
  constructor
  · have hsup := A.supIndep_genEigenspace_of_isUnit_sub (minpoly ℂ A).roots.toFinset hsep
      (minpoly ℂ A).rootMultiplicity
    rw [iSupIndep_iff_supIndep_univ, Finset.supIndep_iff_disjoint_erase]
    intro i _
    have hdisj := Finset.supIndep_iff_disjoint_erase.mp hsup i.1 i.2
    rw [← A.maxGenEigenspace_eq_genEigenspace_rootMultiplicity_minpoly i.1] at hdisj
    refine hdisj.mono_right (Finset.sup_le fun j hj ↦ ?_)
    have hj_mem : j.1 ∈ (minpoly ℂ A).roots.toFinset.erase i.1 :=
      Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hj).1 (Subtype.ext h), j.2⟩
    rw [A.maxGenEigenspace_eq_genEigenspace_rootMultiplicity_minpoly j.1]
    exact Finset.le_sup (f := fun ν ↦ A.genEigenspace ν ((minpoly ℂ A).rootMultiplicity ν)) hj_mem
  · have htop : (⨆ ν ∈ (minpoly ℂ A).roots.toFinset,
        A.genEigenspace ν ((minpoly ℂ A).rootMultiplicity ν)) = ⊤ := by
      rw [← A.ker_aeval_prod_X_sub_C_pow_eq_biSup (minpoly ℂ A).roots.toFinset hsep
        (minpoly ℂ A).rootMultiplicity, h0, LinearMap.ker_zero]
    rw [eq_top_iff, ← htop]
    refine iSup₂_le fun ν hν ↦ ?_
    rw [← A.maxGenEigenspace_eq_genEigenspace_rootMultiplicity_minpoly ν]
    exact le_iSup (fun μ : (minpoly ℂ A).roots.toFinset ↦ A.maxGenEigenspace μ.1) ⟨ν, hν⟩

/-- For any vector `b : V`, `hermiteSpectralProj A μ b ≠ 0` if and only if `μ` is a root of the
minimal `A`-annihilating polynomial
`minpoly ℂ (A.restrict (A.krylovSubmodule_mem_invtSubmodule b))`. -/
theorem hermiteSpectralProj_apply_ne_zero_iff (A : End ℂ V) (μ : ℂ) (b : V) :
    hermiteSpectralProj A μ b ≠ 0 ↔
      (minpoly ℂ (A.restrict (A.krylovSubmodule_mem_invtSubmodule b))).IsRoot μ := by
  classical
  let m_b := minpoly ℂ (A.restrict (A.krylovSubmodule_mem_invtSubmodule b))
  have hm_b_dvd : m_b ∣ minpoly ℂ A := minpoly_restrict_krylovSubmodule_dvd_minpoly A b
  by_cases hμ : (minpoly ℂ A).IsRoot μ
  · let s := (minpoly ℂ A).roots.toFinset
    let n := (minpoly ℂ A).rootMultiplicity
    let q_μ := ∏ ν ∈ s.erase μ, (X - C ν) ^ n ν
    have hmem : μ ∈ s := (mem_roots_toFinset_iff_isRoot A μ).mpr hμ
    have hm_split : (X - C μ) ^ n μ * q_μ = minpoly ℂ A := by
      rw [← prod_roots_minpoly_eq A]
      exact Finset.mul_prod_erase s (fun ν ↦ (X - C ν) ^ n ν) hmem
    constructor
    · intro hne
      by_contra hnot
      have hcop : IsCoprime ((X - C μ) ^ n μ) m_b :=
        ((irreducible_X_sub_C μ).coprime_iff_not_dvd.mpr
          (dvd_iff_isRoot.not.mpr hnot)).pow_left
      have hdvd_q : m_b ∣ q_μ := hcop.symm.dvd_of_dvd_mul_left (hm_split ▸ hm_b_dvd)
      have hdvd_p : m_b ∣ lagrangeHermiteFactor s n μ * q_μ := dvd_mul_of_dvd_right hdvd_q _
      have hzero : aeval A (lagrangeHermiteFactor s n μ * q_μ) b = 0 :=
        (minpoly_restrict_krylovSubmodule_dvd_iff A b _).mp hdvd_p
      have hproj_eq : hermiteSpectralProj A μ b =
          aeval A (lagrangeHermiteFactor s n μ * q_μ) b := by
        simp only [hermiteSpectralProj_eq, hmem, ↓reduceIte, s, n, q_μ]
      exact hne (hproj_eq.trans hzero)
    · intro hroot hzero
      have hker : b ∈ ⨆ ν ∈ s.erase μ, A.genEigenspace ν (n ν) := by
        have hmem_ker : b ∈ LinearMap.ker (hermiteSpectralProj A μ) :=
          LinearMap.mem_ker.mpr hzero
        rw [ker_hermiteSpectralProj] at hmem_ker
        have hsup_eq : (⨆ (ν : ℂ) (_ : ν ≠ μ), A.maxGenEigenspace ν) =
            ⨆ ν ∈ s.erase μ, A.genEigenspace ν (n ν) := by
          refine le_antisymm (iSup₂_le fun ν hν ↦ ?_) (iSup₂_le fun ν hν ↦ ?_)
          · by_cases hνs : ν ∈ s
            · rw [A.maxGenEigenspace_eq_genEigenspace_rootMultiplicity_minpoly ν]
              exact le_biSup (fun c ↦ A.genEigenspace c (n c)) (Finset.mem_erase.mpr ⟨hν, hνs⟩)
            · have hn0 : (minpoly ℂ A).rootMultiplicity ν = 0 :=
                rootMultiplicity_eq_zero ((mem_roots_toFinset_iff_isRoot A ν).not.mp hνs)
              have hbot : A.maxGenEigenspace ν = ⊥ := by
                rw [A.maxGenEigenspace_eq_genEigenspace_rootMultiplicity_minpoly ν, hn0]
                simp
              simp [hbot]
          · rw [← A.maxGenEigenspace_eq_genEigenspace_rootMultiplicity_minpoly ν]
            exact le_iSup₂ (f := fun ν _ ↦ A.maxGenEigenspace ν) ν (Finset.ne_of_mem_erase hν)
        rwa [hsup_eq] at hmem_ker
      have hsep_erase : ∀ a ∈ s.erase μ, ∀ c ∈ s.erase μ, a ≠ c → IsUnit (a - c) :=
        fun _ _ _ _ hne ↦ (sub_ne_zero.mpr hne).isUnit
      rw [← A.ker_aeval_prod_X_sub_C_pow_eq_biSup (s.erase μ) hsep_erase n, LinearMap.mem_ker]
        at hker
      have hdvd_q : m_b ∣ q_μ := (minpoly_restrict_krylovSubmodule_dvd_iff A b q_μ).mpr hker
      have heval : q_μ.eval μ = 0 := eval_eq_zero_of_dvd_of_eval_eq_zero hdvd_q hroot
      have hprod_ne : q_μ.eval μ ≠ 0 := by
        rw [eval_prod]
        refine Finset.prod_ne_zero_iff.mpr fun ν hν ↦ ?_
        simp only [eval_pow, eval_sub, eval_X, eval_C]
        exact pow_ne_zero _ (sub_ne_zero.mpr (Finset.ne_of_mem_erase hν).symm)
      exact hprod_ne heval
  · constructor
    · intro hne
      exact False.elim (hne (by rw [hermiteSpectralProj_of_not_isRoot hμ, LinearMap.zero_apply]))
    · intro hroot
      exact False.elim (hμ (eval_eq_zero_of_dvd_of_eval_eq_zero hm_b_dvd hroot))

/-- **Krylov difference-quotient characterization of nonzero eigenvectors**:
$\ker(A - \mu I) \setminus \{0\} = \{ (m_b / (X - \mu))(A) b : b \in V,\; m_b(\mu) = 0 \}$. -/
theorem eigenspace_sdiff_zero_eq_image_diffQuot (A : End ℂ V) (μ : ℂ) :
    (A.eigenspace μ : Set V) \ {0} =
      {v : V | ∃ b : V,
        (minpoly ℂ (A.restrict (A.krylovSubmodule_mem_invtSubmodule b))).IsRoot μ ∧
        v = aeval A
          (minpoly ℂ (A.restrict (A.krylovSubmodule_mem_invtSubmodule b)) / (X - C μ)) b} := by
  ext v
  constructor
  · rintro ⟨hv_eig, hv_ne⟩
    let A_v := A.restrict (A.krylovSubmodule_mem_invtSubmodule v)
    have hnt : Nontrivial (A.krylovSubmodule v) :=
      ⟨⟨⟨v, A.mem_krylovSubmodule_self v⟩, 0, fun h ↦ hv_ne (congrArg Subtype.val h)⟩⟩
    have hdeg_pos : 0 < (minpoly ℂ A_v).natDegree := LinearMap.natDegree_minpoly_pos A_v
    have hdvd : minpoly ℂ A_v ∣ X - C μ := by
      refine (minpoly_restrict_krylovSubmodule_dvd_iff A v (X - C μ)).mpr ?_
      simpa [Algebra.algebraMap_eq_smul_one, sub_eq_zero] using mem_eigenspace_iff.mp hv_eig
    have hdeg_le : (X - C μ).natDegree ≤ (minpoly ℂ A_v).natDegree := by
      rw [natDegree_X_sub_C]
      exact hdeg_pos
    have hmv : minpoly ℂ A_v = X - C μ :=
      (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (LinearMap.isIntegral A_v))
        (monic_X_sub_C μ) hdvd hdeg_le).symm
    refine ⟨v, ?_, ?_⟩
    · rw [show minpoly ℂ (A.restrict (A.krylovSubmodule_mem_invtSubmodule v)) = X - C μ from hmv]
      simp [IsRoot]
    · rw [show minpoly ℂ (A.restrict (A.krylovSubmodule_mem_invtSubmodule v)) = X - C μ from hmv,
        EuclideanDomain.div_self (monic_X_sub_C μ).ne_zero, map_one, one_apply_eq_self]
  · rintro ⟨b, hroot, rfl⟩
    let A_b := A.restrict (A.krylovSubmodule_mem_invtSubmodule b)
    let m_b := minpoly ℂ A_b
    let q := m_b / (X - C μ)
    have hm_ne : m_b ≠ 0 := minpoly.ne_zero (LinearMap.isIntegral A_b)
    have hdiv : (X - C μ) * q = m_b :=
      EuclideanDomain.mul_div_cancel' (monic_X_sub_C μ).ne_zero (dvd_iff_isRoot.mpr hroot)
    have hq_ne : q ≠ 0 := by
      intro hq0
      rw [hq0, mul_zero] at hdiv
      exact hm_ne hdiv.symm
    have heig : aeval A q b ∈ A.eigenspace μ := by
      rw [mem_eigenspace_iff]
      have hX : aeval A (X - C μ) = A - μ • (1 : End ℂ V) := by
        simp [Algebra.algebraMap_eq_smul_one]
      have hsub : (A - μ • (1 : End ℂ V)) (aeval A q b) = 0 := by
        rw [← hX, ← mul_apply_eq_comp, ← map_mul, hdiv]
        exact aeval_minpoly_restrict_krylovSubmodule_apply A b
      simpa [sub_eq_zero] using hsub
    have hne : aeval A q b ≠ 0 := by
      intro hzero
      have hdvd : m_b ∣ q := (minpoly_restrict_krylovSubmodule_dvd_iff A b q).mpr hzero
      have hle := natDegree_le_of_dvd hdvd hq_ne
      have hdeg_mul : m_b.natDegree = 1 + q.natDegree := by
        rw [← hdiv, natDegree_mul (monic_X_sub_C μ).ne_zero hq_ne, natDegree_X_sub_C]
      omega
    exact ⟨heig, hne⟩

/-- **Krylov difference-quotient spanning formula**: $\ker(A - \mu I)$ is the $\mathbb{C}$-span
of $\{ (m_b / (X - \mu))(A) b : b \in V,\; m_b(\mu) = 0 \}$. -/
theorem eigenspace_eq_span_diffQuot (A : End ℂ V) (μ : ℂ) :
    A.eigenspace μ =
      Submodule.span ℂ
        {v : V | ∃ b : V,
          (minpoly ℂ (A.restrict (A.krylovSubmodule_mem_invtSubmodule b))).IsRoot μ ∧
          v = aeval A
            (minpoly ℂ (A.restrict (A.krylovSubmodule_mem_invtSubmodule b)) / (X - C μ)) b} := by
  rw [← eigenspace_sdiff_zero_eq_image_diffQuot A μ]
  refine le_antisymm (fun v hv ↦ ?_) (Submodule.span_le.mpr fun _ hv ↦ hv.1)
  by_cases hv0 : v = 0
  · subst hv0; exact zero_mem _
  · exact Submodule.subset_span ⟨hv, hv0⟩

end Algebraic

end HermiteSpectralProj

/-! ### Adjoints on finite-dimensional complex inner product spaces -/

section Adjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Taking the adjoint commutes with polynomial evaluation up to conjugating coefficients:
`(Polynomial.aeval A q).adjoint = Polynomial.aeval A.adjoint (q.map (starRingEnd ℂ))`. -/
theorem adjoint_aeval (A : End ℂ H) (q : ℂ[X]) :
    (aeval A q).adjoint = aeval A.adjoint (q.map (starRingEnd ℂ)) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, Polynomial.map_add, map_add, hp, hq]
  | monomial n a =>
    simp only [aeval_monomial, Polynomial.map_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, ← LinearMap.star_eq_adjoint]
    rw [star_smul, star_pow]
    rfl

/-- The minimal polynomial of `A.adjoint` is the coefficientwise complex conjugate of `minpoly ℂ A`.
-/
theorem minpoly_adjoint (A : End ℂ H) :
    minpoly ℂ A.adjoint = (minpoly ℂ A).map (starRingEnd ℂ) := by
  have hm : (minpoly ℂ A).Monic := minpoly.monic (LinearMap.isIntegral A)
  have hm_conj : ((minpoly ℂ A).map (starRingEnd ℂ)).Monic := hm.map (starRingEnd ℂ)
  have hm_adj : (minpoly ℂ A.adjoint).Monic :=
    minpoly.monic (LinearMap.isIntegral (A.adjoint : End ℂ H))
  have haev_adj : aeval (A.adjoint : End ℂ H) ((minpoly ℂ A).map (starRingEnd ℂ)) = 0 := by
    rw [← adjoint_aeval A, minpoly.aeval, map_zero]
  have hdvd₁ : minpoly ℂ A.adjoint ∣ (minpoly ℂ A).map (starRingEnd ℂ) :=
    minpoly.dvd ℂ (A.adjoint : End ℂ H) haev_adj
  have haev : aeval A ((minpoly ℂ A.adjoint).map (starRingEnd ℂ)) = 0 := by
    have h := adjoint_aeval (A.adjoint : End ℂ H) (minpoly ℂ A.adjoint)
    rw [LinearMap.adjoint_adjoint, minpoly.aeval, map_zero] at h
    exact h.symm
  have hdvd₂ : (minpoly ℂ A).map (starRingEnd ℂ) ∣ minpoly ℂ A.adjoint := by
    have h := minpoly.dvd ℂ A haev
    have hmap := map_dvd (starRingEnd ℂ) h
    have hcomp : ((minpoly ℂ A.adjoint).map (starRingEnd ℂ)).map (starRingEnd ℂ) =
        minpoly ℂ A.adjoint := by
      rw [Polynomial.map_map]; simp
    rwa [hcomp] at hmap
  exact (eq_of_monic_of_dvd_of_natDegree_le hm_adj hm_conj hdvd₁
    (natDegree_le_of_dvd hdvd₂ hm_adj.ne_zero)).symm

/-- `star μ` is a root of `minpoly ℂ A.adjoint` if and only if `μ` is a root of `minpoly ℂ A`. -/
@[grind =]
theorem isRoot_minpoly_adjoint_iff (A : End ℂ H) (μ : ℂ) :
    (minpoly ℂ A.adjoint).IsRoot (star μ) ↔ (minpoly ℂ A).IsRoot μ := by
  rw [minpoly_adjoint, IsRoot.def, eval_map, ← starRingEnd_apply, eval₂_hom, map_eq_zero]
  rfl

/-- The root multiplicity of `star μ` in `minpoly ℂ A.adjoint` equals the root multiplicity of `μ`
in `minpoly ℂ A`. -/
@[grind =]
theorem rootMultiplicity_minpoly_adjoint (A : End ℂ H) (μ : ℂ) :
    (minpoly ℂ A.adjoint).rootMultiplicity (star μ) = (minpoly ℂ A).rootMultiplicity μ := by
  rw [minpoly_adjoint]
  have hm_ne : minpoly ℂ A ≠ 0 := minpoly_ne_zero_complex A
  have hmap_ne : (minpoly ℂ A).map (starRingEnd ℂ) ≠ 0 := map_ne_zero hm_ne
  refine le_antisymm ?_ ?_
  · rw [le_rootMultiplicity_iff hm_ne]
    have hdvd := pow_rootMultiplicity_dvd ((minpoly ℂ A).map (starRingEnd ℂ)) (star μ)
    have hdv' := map_dvd (starRingEnd ℂ) hdvd
    have hcomp : ((minpoly ℂ A).map (starRingEnd ℂ)).map (starRingEnd ℂ) = minpoly ℂ A := by
      rw [Polynomial.map_map]; simp
    simpa only [Polynomial.map_pow, Polynomial.map_sub, map_X, map_C, hcomp,
      starRingEnd_apply, star_star] using hdv'
  · rw [le_rootMultiplicity_iff hmap_ne]
    have hdvd := map_dvd (starRingEnd ℂ) (pow_rootMultiplicity_dvd (minpoly ℂ A) μ)
    simpa only [Polynomial.map_pow, Polynomial.map_sub, map_X, map_C, starRingEnd_apply] using hdvd

/-- Adjoint of a Lagrange–Hermite spectral projector:
`(hermiteSpectralProj A μ).adjoint = hermiteSpectralProj A.adjoint (star μ)`. -/
theorem adjoint_hermiteSpectralProj (A : End ℂ H) (μ : ℂ) :
    (hermiteSpectralProj A μ).adjoint = hermiteSpectralProj A.adjoint (star μ) := by
  classical
  by_cases hμ : (minpoly ℂ A).IsRoot μ
  · have hμ_adj : (minpoly ℂ A.adjoint).IsRoot (star μ) :=
      (isRoot_minpoly_adjoint_iff A μ).mpr hμ
    rw [hermiteSpectralProj_eq_aeval_hermiteInterpolant A hμ,
      hermiteSpectralProj_eq_aeval_hermiteInterpolant (A.adjoint : End ℂ H) hμ_adj, adjoint_aeval]
    congr 1
    let d : ℂ → ℕ → ℂ := fun ν k ↦ if ν = μ ∧ k = 0 then 1 else 0
    let p := hermiteInterpolant (minpoly ℂ A) d
    have hdeg_p : (p.map (starRingEnd ℂ)).degree < (minpoly ℂ A.adjoint).degree := by
      have hdeg := degree_hermiteInterpolant_lt (minpoly.monic (LinearMap.isIntegral A)) d
      have hp_deg : (p.map (starRingEnd ℂ)).degree = p.degree :=
        degree_map_eq_of_injective (starRingEnd ℂ).injective p
      have hm_deg : (minpoly ℂ A.adjoint).degree = (minpoly ℂ A).degree := by
        rw [minpoly_adjoint]
        exact degree_map_eq_of_injective (starRingEnd ℂ).injective _
      rwa [hp_deg, hm_deg]
    refine eq_hermiteInterpolant_of_degree_lt
      (minpoly.monic (LinearMap.isIntegral (A.adjoint : End ℂ H)))
      (IsAlgClosed.splits (minpoly ℂ A.adjoint)) hdeg_p fun ν j hj ↦ ?_
    rw [← star_star ν, rootMultiplicity_minpoly_adjoint A (star ν)] at hj
    have heval := eval_iterate_derivative_hermiteInterpolant
      (minpoly.monic (LinearMap.isIntegral A)) d hj
    rw [iterate_derivative_map, eval_map,
      show ν = starRingEnd ℂ (star ν) from (Complex.conj_conj ν).symm,
      eval₂_hom, starRingEnd_apply, heval]
    by_cases hνμ : ν = star μ
    · subst hνμ; cases j <;> simp [d]
    · have h1 : (starRingEnd ℂ) ν ≠ μ := fun h ↦ hνμ (by rw [← h, starRingEnd_apply, star_star])
      have h2 : ν ≠ (starRingEnd ℂ) μ := hνμ
      simp [d, h1, h2]
  · have hμ_adj : ¬ (minpoly ℂ A.adjoint).IsRoot (star μ) := by
      rwa [isRoot_minpoly_adjoint_iff]
    rw [hermiteSpectralProj_of_not_isRoot hμ,
      hermiteSpectralProj_of_not_isRoot (A := (A.adjoint : End ℂ H)) hμ_adj, map_zero]

/-- Sum of adjoint spectral projectors equals `1`. -/
theorem sum_adjoint_hermiteSpectralProj [DecidableEq ℂ] (A : End ℂ H) :
    ∑ μ ∈ (minpoly ℂ A).roots.toFinset, (hermiteSpectralProj A μ).adjoint = 1 := by
  have hsum := congrArg LinearMap.adjoint (sum_hermiteSpectralProj A)
  simpa only [map_sum, LinearMap.adjoint_one] using hsum

/-- Kernel of `1 - (hermiteSpectralProj A μ).adjoint` equals
`maxGenEigenspace A.adjoint (star μ)`. -/
theorem ker_one_sub_adjoint_hermiteSpectralProj (A : End ℂ H) (μ : ℂ) :
    LinearMap.ker (1 - (hermiteSpectralProj A μ).adjoint) =
      maxGenEigenspace (A.adjoint : End ℂ H) (star μ) := by
  rw [adjoint_hermiteSpectralProj, ker_one_sub_hermiteSpectralProj]

/-- Kernel of `(hermiteSpectralProj A μ).adjoint` equals
`⨆ (ν : ℂ) (_ : ν ≠ μ), maxGenEigenspace A.adjoint (star ν)`. -/
theorem ker_adjoint_hermiteSpectralProj (A : End ℂ H) (μ : ℂ) :
    LinearMap.ker (hermiteSpectralProj A μ).adjoint =
      ⨆ (ν : ℂ) (_ : ν ≠ μ), maxGenEigenspace (A.adjoint : End ℂ H) (star ν) := by
  rw [adjoint_hermiteSpectralProj, ker_hermiteSpectralProj]
  refine le_antisymm (iSup₂_le fun τ hτ ↦ ?_) (iSup₂_le fun ν hν ↦ ?_)
  · refine le_iSup_of_le (star τ) (le_iSup_of_le (fun h ↦ hτ (by rw [← h, star_star])) ?_)
    rw [star_star]
  · exact le_iSup_of_le (star ν) (le_iSup_of_le (fun h ↦ hν (star_injective h)) le_rfl)

/-- For a normal operator `A` (`IsStarNormal A`), every Lagrange–Hermite spectral projector is
self-adjoint: `(hermiteSpectralProj A μ).adjoint = hermiteSpectralProj A μ`. -/
theorem adjoint_hermiteSpectralProj_eq_of_isStarNormal (A : End ℂ H) [IsStarNormal A] (μ : ℂ) :
    (hermiteSpectralProj A μ).adjoint = hermiteSpectralProj A μ := by
  classical
  have := FiniteDimensional.completeSpace ℂ H
  have hnorm : IsStarNormal (hermiteSpectralProj A μ) := by
    by_cases hμ : (minpoly ℂ A).IsRoot μ
    · rw [hermiteSpectralProj_eq_aeval_hermiteInterpolant A hμ]
      let q := hermiteInterpolant (minpoly ℂ A) (fun ν k ↦ if ν = μ ∧ k = 0 then 1 else 0)
      have hcomm : Commute (A.adjoint : End ℂ H) A := by
        simpa only [LinearMap.star_eq_adjoint] using (star_comm_self (x := A))
      have hcomm_pq (p : ℂ[X]) :
          Commute (aeval (A.adjoint : End ℂ H) (p.map (starRingEnd ℂ))) (aeval A p) := by
        have h1 : ∀ m n : ℕ, Commute ((A.adjoint : End ℂ H) ^ m) (A ^ n) := fun m n ↦
          (hcomm.pow_left m).pow_right n
        have h2 (m : ℕ) (r : ℂ[X]) : Commute ((A.adjoint : End ℂ H) ^ m) (aeval A r) := by
          induction r using Polynomial.induction_on' with
          | add p₁ p₂ hp₁ hp₂ => rw [map_add]; exact hp₁.add_right hp₂
          | monomial n c =>
            rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
            exact (h1 m n).smul_right c
        have h3 (r₁ r₂ : ℂ[X]) : Commute (aeval (A.adjoint : End ℂ H) r₁) (aeval A r₂) := by
          induction r₁ using Polynomial.induction_on' with
          | add p₁ p₂ hp₁ hp₂ => rw [map_add]; exact hp₁.add_left hp₂
          | monomial m c =>
            rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
            exact (h2 m r₂).smul_left c
        exact h3 (p.map (starRingEnd ℂ)) p
      refine ⟨?_⟩
      rw [LinearMap.star_eq_adjoint, adjoint_aeval]
      exact hcomm_pq q
    · rw [hermiteSpectralProj_of_not_isRoot hμ]
      exact inferInstance
  let E_clm := _root_.Module.End.toContinuousLinearMap H (hermiteSpectralProj A μ)
  have hidem : IsIdempotentElem E_clm := by
    rw [IsIdempotentElem, ← map_mul, hermiteSpectralProj_mul_self]
  have hsa : IsSelfAdjoint E_clm :=
    ContinuousLinearMap.IsIdempotentElem.isSelfAdjoint_iff_isStarNormal hidem |>.mpr
      (LinearMap.isStarNormal_toContinuousLinearMap _)
  exact LinearMap.isSelfAdjoint_iff'.mp
    ((ContinuousLinearMap.isSelfAdjoint_toLinearMap_iff E_clm).mpr hsa)

end Adjoint

end PaperLib.Module.End
