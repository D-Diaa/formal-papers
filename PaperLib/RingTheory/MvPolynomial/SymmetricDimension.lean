/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.Topology.MetricSpace.Pseudo.Real
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Homogeneous

import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Dimensions, Partition Asymptotics, and Degree Filtrations of Symmetric Polynomials

This module develops the bounded-total-degree filtration of symmetric multivariate polynomials,
its monomial symmetric basis, Szekeres restricted-partition dimension bounds and asymptotics,
and the degree sandwich comparing ordinary total degree with total degree in the elementary
symmetric generators. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.MvPolynomial.symmetricRestrictTotalDegree`: `R`-submodule of symmetric polynomials
  in `σ` of total degree at most `m`.
- `PaperLib.MvPolynomial.renameSymmetricRestrictTotalDegree`: variable-renaming linear equivalence
  between bounded-degree symmetric polynomial submodules.
- `PaperLib.MvPolynomial.symmExponents`: finite set of non-increasing `k`-tuples of natural numbers
  with coordinate sum at most `m`.
- `PaperLib.MvPolynomial.monomialSymm`: monomial symmetric orbit sum associated to an exponent
  tuple.
- `PaperLib.MvPolynomial.symmCoordMap`, `PaperLib.MvPolynomial.symmRestrictTotalDegreeBasis`:
  coordinate isomorphism and monomial symmetric `R`-basis of
  `symmetricRestrictTotalDegree (Fin k) R m`.
- `PaperLib.MvPolynomial.esymmImage`: `R`-submodule of symmetric polynomials in `Fin k` expressible
  as polynomials of total degree at most `m` in the elementary symmetric polynomials `e₁, ..., eₖ`.

## Main results

- `PaperLib.MvPolynomial.mem_symmetricRestrictTotalDegree_iff`,
  `PaperLib.MvPolynomial.symmetricRestrictTotalDegree_mono`,
  `PaperLib.MvPolynomial.symmetricRestrictTotalDegree_le_restrictTotalDegree`,
  `PaperLib.MvPolynomial.symmetricHomogeneousSubmodule_le_symmetricRestrictTotalDegree`: basic API
  and filtration inclusions for `symmetricRestrictTotalDegree`.
- `PaperLib.MvPolynomial.coeff_monomialSymm`,
  `PaperLib.MvPolynomial.coeff_monomialSymm_of_antitone`,
  `PaperLib.MvPolynomial.isSymmetric_monomialSymm`,
  `PaperLib.MvPolynomial.totalDegree_monomialSymm_le`,
  `PaperLib.MvPolynomial.symmCoordMap_bijective`,
  `PaperLib.MvPolynomial.finrank_symmetricRestrictTotalDegree`,
  `PaperLib.MvPolynomial.finrank_symmetricRestrictTotalDegree_fintype`: monomial symmetric basis and
  exact rank formula.
- `PaperLib.MvPolynomial.choose_le_factorial_mul_card_symmExponents`,
  `PaperLib.MvPolynomial.choose_div_factorial_le_card_symmExponents`,
  `PaperLib.MvPolynomial.factorial_mul_card_symmExponents_le_choose`,
  `PaperLib.MvPolynomial.card_symmExponents_le_choose_div_factorial`,
  `PaperLib.MvPolynomial.exists_abs_card_symmExponents_sub_le`,
  `PaperLib.MvPolynomial.exists_abs_finrank_symmetricRestrictTotalDegree_sub_le`,
  `PaperLib.MvPolynomial.tendsto_card_symmExponents_asymptotic`,
  `PaperLib.MvPolynomial.tendsto_finrank_symmetricRestrictTotalDegree_asymptotic`: Szekeres
  restricted-partition bounds, quantitative `O(m^{k - 1})` remainder, and `m^k / (k!)^2`
  asymptotic rank.
- `PaperLib.MvPolynomial.totalDegree_aeval_esymm_le_weightedTotalDegree`,
  `PaperLib.MvPolynomial.totalDegree_aeval_esymm_eq_weightedTotalDegree`,
  `PaperLib.MvPolynomial.esymmImage_le_symmetricRestrictTotalDegree`,
  `PaperLib.MvPolynomial.symmetricRestrictTotalDegree_le_esymmImage`,
  `PaperLib.MvPolynomial.finrank_esymmImage`: exact `(1, 2, ..., k)`-weighted degree identity,
  two-sided degree sandwich, and rank formula `(m + k).choose k`.
- `PaperLib.MvPolynomial.finrank_symmetricRestrictTotalDegree_fin_two_zero`,
  `PaperLib.MvPolynomial.finrank_symmetricRestrictTotalDegree_fin_two_one`,
  `PaperLib.MvPolynomial.finrank_symmetricRestrictTotalDegree_fin_two_two`,
  `PaperLib.MvPolynomial.esymm_fin_two_pow_sharpness`,
  `PaperLib.MvPolynomial.esymm_one_pow_sharpness`: concrete bivariate ranks and sharpness
  examples for both sandwich inclusions.

## References

- I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, `doi:10.1093/oso/9780198534891.001.0001`.
- N. Bourbaki, *Algebra I. Chapters 1–3*, Springer, Berlin, 1998, ISBN `3-540-64243-9`.
- S. Lang, *Algebra*, 3rd ed., Graduate Texts in Mathematics **211**, Springer, New York, 2002,
  `doi:10.1007/978-1-4613-0041-0`.

## Tags

symmetric polynomials, monomial symmetric basis, restricted partitions, Szekeres bounds,
elementary symmetric polynomials, degree filtration
-/

public section

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial
open Equiv (Perm)

/-! ### 1. Bounded-Total-Degree Symmetric Submodules -/

section SymmetricRestrictTotalDegree

variable (σ R : Type*) [CommSemiring R]

/-- The `R`-submodule of symmetric multivariate polynomials in `σ` of total degree at most `m`. -/
@[expose] noncomputable def symmetricRestrictTotalDegree (m : ℕ) :
    Submodule R (MvPolynomial σ R) :=
  (symmetricSubalgebra σ R).toSubmodule ⊓ restrictTotalDegree σ R m

/-- Definitional unfolding of `PaperLib.MvPolynomial.symmetricRestrictTotalDegree`. -/
theorem symmetricRestrictTotalDegree_def (m : ℕ) :
    symmetricRestrictTotalDegree σ R m =
      (symmetricSubalgebra σ R).toSubmodule ⊓ restrictTotalDegree σ R m :=
  rfl

variable {σ R}

/-- Membership characterization for `PaperLib.MvPolynomial.symmetricRestrictTotalDegree`: `p`
belongs to `symmetricRestrictTotalDegree σ R m` iff `p` is symmetric and has total degree at most
`m`. -/
theorem mem_symmetricRestrictTotalDegree_iff {m : ℕ} {p : MvPolynomial σ R} :
    p ∈ symmetricRestrictTotalDegree σ R m ↔ p.IsSymmetric ∧ p.totalDegree ≤ m := by
  rw [symmetricRestrictTotalDegree_def, Submodule.mem_inf, Subalgebra.mem_toSubmodule,
    mem_symmetricSubalgebra, mem_restrictTotalDegree]

/-- The bounded-total-degree symmetric filtration is monotone in the degree bound. -/
@[gcongr]
theorem symmetricRestrictTotalDegree_mono {m n : ℕ} (h : m ≤ n) :
    symmetricRestrictTotalDegree σ R m ≤ symmetricRestrictTotalDegree σ R n := fun _ hp ↦ by
  rw [mem_symmetricRestrictTotalDegree_iff] at hp ⊢
  exact ⟨hp.1, hp.2.trans h⟩

/-- Every bounded-degree symmetric polynomial lies in `MvPolynomial.restrictTotalDegree`. -/
theorem symmetricRestrictTotalDegree_le_restrictTotalDegree (m : ℕ) :
    symmetricRestrictTotalDegree σ R m ≤ restrictTotalDegree σ R m :=
  inf_le_right

/-- Every symmetric homogeneous polynomial of degree `d ≤ m` lies in
`symmetricRestrictTotalDegree σ R m`. -/
theorem symmetricHomogeneousSubmodule_le_symmetricRestrictTotalDegree {d m : ℕ} (h : d ≤ m) :
    TauCeti.symmetricHomogeneousSubmodule σ R d ≤ symmetricRestrictTotalDegree σ R m := fun p hp ↦
  by
  rw [TauCeti.mem_symmetricHomogeneousSubmodule] at hp
  rw [mem_symmetricRestrictTotalDegree_iff]
  refine ⟨hp.1, ?_⟩
  by_cases hp0 : p = 0
  · simp [hp0]
  · exact (hp.2.totalDegree hp0).le.trans h

/-- Renaming variables along a bijection induces an `R`-linear equivalence on bounded-degree
symmetric polynomial submodules. -/
@[expose] noncomputable def renameSymmetricRestrictTotalDegree {τ : Type*} (e : σ ≃ τ) (m : ℕ) :
    symmetricRestrictTotalDegree σ R m ≃ₗ[R] symmetricRestrictTotalDegree τ R m :=
  LinearEquiv.ofLinearMap
    (((rename e).toLinearMap.comp (symmetricRestrictTotalDegree σ R m).subtype).codRestrict
      (symmetricRestrictTotalDegree τ R m) fun p ↦ by
        obtain ⟨hsym, hdeg⟩ := mem_symmetricRestrictTotalDegree_iff.mp p.2
        exact mem_symmetricRestrictTotalDegree_iff.mpr
          ⟨hsym.rename e, (totalDegree_rename_le e p.1).trans hdeg⟩)
    (((rename e.symm).toLinearMap.comp (symmetricRestrictTotalDegree τ R m).subtype).codRestrict
      (symmetricRestrictTotalDegree σ R m) fun p ↦ by
        obtain ⟨hsym, hdeg⟩ := mem_symmetricRestrictTotalDegree_iff.mp p.2
        exact mem_symmetricRestrictTotalDegree_iff.mpr
          ⟨hsym.rename e.symm, (totalDegree_rename_le e.symm p.1).trans hdeg⟩)
    (LinearMap.ext fun p ↦ Subtype.ext <| by simp)
    (LinearMap.ext fun p ↦ Subtype.ext <| by simp)

@[simp]
theorem renameSymmetricRestrictTotalDegree_apply_coe {τ : Type*} (e : σ ≃ τ) (m : ℕ)
    (p : symmetricRestrictTotalDegree σ R m) :
    ((renameSymmetricRestrictTotalDegree e m p : symmetricRestrictTotalDegree τ R m) :
      MvPolynomial τ R) = rename e p.1 :=
  rfl

@[simp]
theorem renameSymmetricRestrictTotalDegree_symm_apply_coe {τ : Type*} (e : σ ≃ τ) (m : ℕ)
    (p : symmetricRestrictTotalDegree τ R m) :
    (((renameSymmetricRestrictTotalDegree e m).symm p : symmetricRestrictTotalDegree σ R m) :
      MvPolynomial σ R) = rename e.symm p.1 :=
  rfl

end SymmetricRestrictTotalDegree

/-! ### 2. Non-Increasing Exponent Tuples, Monomial Symmetric Basis, and Exact Rank -/

section MonomialSymmBasis

/-- The finite set of non-increasing `k`-tuples of natural numbers with coordinate sum at most
`m`, indexing the monomial symmetric basis of `symmetricRestrictTotalDegree (Fin k) R m`. -/
@[expose] def symmExponents (k m : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.Iic m).filter fun μ ↦
    Antitone μ ∧ ∑ i, μ i ≤ m

/-- Membership characterization for `PaperLib.MvPolynomial.symmExponents`: `μ` belongs to
`symmExponents k m` iff `μ` is antitone and its coordinate sum is at most `m`. -/
theorem mem_symmExponents_iff {k m : ℕ} {μ : Fin k → ℕ} :
    μ ∈ symmExponents k m ↔ Antitone μ ∧ ∑ i, μ i ≤ m := by
  simp only [symmExponents, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic,
    and_iff_right_iff_imp]
  intro h i
  exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans h.2

/-- The exponent index set `symmExponents k m` is monotone in the total-degree bound `m`. -/
@[gcongr]
theorem symmExponents_mono {k m n : ℕ} (h : m ≤ n) :
    symmExponents k m ⊆ symmExponents k n := fun _ hμ ↦ by
  rw [mem_symmExponents_iff] at hμ ⊢
  exact ⟨hμ.1, hμ.2.trans h⟩

/-- The monomial symmetric orbit sum associated to an exponent tuple `μ : Fin k → ℕ`: the sum of
all distinct monomials whose exponent tuple lies in the `Perm (Fin k)`-orbit of `μ`. -/
@[expose] noncomputable def monomialSymm (k : ℕ) (R : Type*) [CommSemiring R] (μ : Fin k → ℕ) :
    MvPolynomial (Fin k) R :=
  ∑ e ∈ (Finset.univ : Finset (Perm (Fin k))).image (fun π : Perm (Fin k) ↦ μ ∘ π),
    monomial (Finsupp.equivFunOnFinite.symm e) (1 : R)

/-- Definitional unfolding of `PaperLib.MvPolynomial.monomialSymm`. -/
theorem monomialSymm_def (k : ℕ) (R : Type*) [CommSemiring R] (μ : Fin k → ℕ) :
    monomialSymm k R μ =
      ∑ e ∈ (Finset.univ : Finset (Perm (Fin k))).image (fun π : Perm (Fin k) ↦ μ ∘ π),
        monomial (Finsupp.equivFunOnFinite.symm e) (1 : R) :=
  rfl

section CommSemiring

variable {k : ℕ} {R : Type*} [CommSemiring R]

/-- The coefficient of `monomialSymm k R μ` at an exponent `d` is `1` if `d` lies in the
permutation orbit of `μ` and `0` otherwise. -/
theorem coeff_monomialSymm (μ : Fin k → ℕ) (d : Fin k →₀ ℕ) :
    (monomialSymm k R μ).coeff d =
      if ∃ π : Perm (Fin k), μ ∘ π = d then 1 else 0 := by
  classical
  rw [monomialSymm_def, coeff_sum]
  by_cases h : (d : Fin k → ℕ) ∈
      (Finset.univ : Finset (Perm (Fin k))).image (fun π : Perm (Fin k) ↦ μ ∘ π)
  · have hex : ∃ π : Perm (Fin k), μ ∘ π = d := by
      simpa [Finset.mem_image] using h
    have hdd : Finsupp.equivFunOnFinite.symm (d : Fin k → ℕ) = d := Finsupp.ext fun _ ↦ rfl
    rw [ite_eq_left hex, Finset.sum_eq_single (d : Fin k → ℕ)]
    · rw [coeff_monomial, ite_eq_left hdd]
    · intro e _ hed
      rw [coeff_monomial, ite_eq_right]
      intro hEq
      exact hed (funext fun i ↦ DFunLike.congr_fun hEq i)
    · intro hd
      exact absurd h hd
  · have hnex : ¬ ∃ π : Perm (Fin k), μ ∘ π = d := by
      simpa [Finset.mem_image] using h
    rw [ite_eq_right hnex]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    rw [coeff_monomial, ite_eq_right]
    intro hEq
    have hed : e = (d : Fin k → ℕ) := funext fun i ↦ DFunLike.congr_fun hEq i
    exact h (hed ▸ he)

/-- On antitone exponent tuples, the coefficients of `monomialSymm` form a Kronecker delta. -/
theorem coeff_monomialSymm_of_antitone {μ ν : Fin k → ℕ} (hμ : Antitone μ) (hν : Antitone ν) :
    (monomialSymm k R μ).coeff (Finsupp.equivFunOnFinite.symm ν) =
      if μ = ν then 1 else 0 := by
  rw [coeff_monomialSymm]
  have hiff : (∃ π : Perm (Fin k), μ ∘ π = (Finsupp.equivFunOnFinite.symm ν : Fin k → ℕ)) ↔
      μ = ν := by
    constructor
    · rintro ⟨π, hπ⟩
      have hν' : μ ∘ π = ν := by simpa using hπ
      have h1 : Antitone (μ ∘ (Equiv.refl (Fin k) : Perm (Fin k))) := hμ
      have h2 : Antitone (μ ∘ π) := hν'.symm ▸ hν
      simpa [hν'] using Tuple.unique_antitone h1 h2
    · rintro rfl
      exact ⟨Equiv.refl (Fin k), by simp⟩
  exact if_congr hiff rfl rfl

/-- Every monomial symmetric orbit sum is symmetric. -/
theorem isSymmetric_monomialSymm (μ : Fin k → ℕ) : (monomialSymm k R μ).IsSymmetric := by
  intro σ
  ext d
  have hdom : (rename σ (monomialSymm k R μ)).coeff d =
      (monomialSymm k R μ).coeff (Finsupp.mapDomain σ.symm d) := by
    have h := coeff_rename_mapDomain σ σ.injective (monomialSymm k R μ)
      (Finsupp.mapDomain σ.symm d)
    have hmap : Finsupp.mapDomain σ (Finsupp.mapDomain σ.symm d) = d := by
      rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
    simpa [hmap] using h
  rw [hdom, coeff_monomialSymm, coeff_monomialSymm]
  have hfun : (Finsupp.mapDomain σ.symm d : Fin k → ℕ) = (d : Fin k → ℕ) ∘ σ := by
    funext i
    simp [Finsupp.mapDomain_equiv_apply]
  have hiff : (∃ π : Perm (Fin k), μ ∘ π = (Finsupp.mapDomain σ.symm d : Fin k → ℕ)) ↔
      ∃ π : Perm (Fin k), μ ∘ π = (d : Fin k → ℕ) := by
    rw [hfun]
    constructor
    · rintro ⟨π, hπ⟩
      refine ⟨σ.symm.trans π, ?_⟩
      funext i
      simpa [Function.comp] using congrFun hπ (σ.symm i)
    · rintro ⟨π, hπ⟩
      refine ⟨σ.trans π, ?_⟩
      funext i
      simpa [Function.comp] using congrFun hπ (σ i)
  exact if_congr hiff rfl rfl

/-- The total degree of `monomialSymm k R μ` is at most the coordinate sum of `μ`. -/
theorem totalDegree_monomialSymm_le (μ : Fin k → ℕ) :
    (monomialSymm k R μ).totalDegree ≤ ∑ i, μ i := by
  rw [monomialSymm_def]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun e he ↦ ?_)
  rcases Finset.mem_image.mp he with ⟨π, -, rfl⟩
  refine (totalDegree_monomial_le _ _).trans ?_
  have hsum : ((Finsupp.equivFunOnFinite.symm (μ ∘ π)).sum fun _ ↦ id) = ∑ i, μ (π i) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp
  rw [hsum, Equiv.sum_comp π μ]

/-- A monomial symmetric orbit sum of coordinate sum at most `m` lies in
`symmetricRestrictTotalDegree (Fin k) R m`. -/
theorem monomialSymm_mem_symmetricRestrictTotalDegree {m : ℕ} {μ : Fin k → ℕ}
    (hμ : ∑ i, μ i ≤ m) :
    monomialSymm k R μ ∈ symmetricRestrictTotalDegree (Fin k) R m :=
  mem_symmetricRestrictTotalDegree_iff.mpr
    ⟨isSymmetric_monomialSymm μ, (totalDegree_monomialSymm_le μ).trans hμ⟩

private lemma coeff_eq_coeff_comp_perm {p : MvPolynomial (Fin k) R} (hp : p.IsSymmetric)
    (d : Fin k →₀ ℕ) (π : Perm (Fin k)) :
    p.coeff d = p.coeff (Finsupp.equivFunOnFinite.symm ((d : Fin k → ℕ) ∘ π)) := by
  have hmap : Finsupp.mapDomain π.symm d = Finsupp.equivFunOnFinite.symm ((d : Fin k → ℕ) ∘ π) := by
    ext i
    simp [Finsupp.mapDomain_equiv_apply]
  rw [← hmap]
  conv_rhs => rw [← hp π.symm]
  exact (coeff_rename_mapDomain π.symm π.symm.injective p d).symm

private lemma coeff_eq_zero_of_totalDegree_lt_degree {m : ℕ}
    {p : MvPolynomial (Fin k) R} (hdeg : p.totalDegree ≤ m) {d : Fin k →₀ ℕ}
    (hd : m < d.degree) : p.coeff d = 0 := by
  by_contra hne
  have hle : d.degree ≤ p.totalDegree := by
    rw [Finsupp.degree_eq_sum, ← Finsupp.sum_fintype d (fun _ e ↦ e) (fun _ ↦ rfl)]
    exact le_totalDegree (mem_support_iff.mpr hne)
  omega

variable (k R)

/-- The coordinate linear map sending a bounded-degree symmetric polynomial in `Fin k` to its
coefficients at the non-increasing exponent tuples `symmExponents k m`. -/
@[expose] noncomputable def symmCoordMap (m : ℕ) :
    symmetricRestrictTotalDegree (Fin k) R m →ₗ[R] (symmExponents k m →₀ R) :=
  (Finsupp.linearEquivFunOnFinite R R (symmExponents k m)).symm.toLinearMap ∘ₗ
    LinearMap.pi fun μ ↦
      (lcoeff (R := R) (Finsupp.equivFunOnFinite.symm μ.1)).comp
        (symmetricRestrictTotalDegree (Fin k) R m).subtype

@[simp]
theorem symmCoordMap_apply (m : ℕ) (p : symmetricRestrictTotalDegree (Fin k) R m)
    (μ : symmExponents k m) :
    symmCoordMap k R m p μ = (p : MvPolynomial (Fin k) R).coeff
      (Finsupp.equivFunOnFinite.symm μ.1) := by
  simp [symmCoordMap]

/-- `symmCoordMap k R m` is bijective: a bounded-degree symmetric polynomial is uniquely
determined by, and may have arbitrarily prescribed, coefficients at the antitone exponent tuples
`symmExponents k m`. -/
theorem symmCoordMap_bijective (m : ℕ) : Function.Bijective (symmCoordMap k R m) := by
  constructor
  · intro p q hpq
    obtain ⟨hp_sym, hp_deg⟩ := mem_symmetricRestrictTotalDegree_iff.mp p.2
    obtain ⟨hq_sym, hq_deg⟩ := mem_symmetricRestrictTotalDegree_iff.mp q.2
    refine Subtype.ext (MvPolynomial.ext _ _ fun d ↦ ?_)
    by_cases hd : d.degree ≤ m
    · let π := Tuple.sortDesc (d : Fin k → ℕ)
      let μ : Fin k → ℕ := (d : Fin k → ℕ) ∘ π
      have hμ_mem : μ ∈ symmExponents k m := by
        rw [mem_symmExponents_iff]
        refine ⟨Tuple.antitone_sortDesc (d : Fin k → ℕ), ?_⟩
        simpa [μ, Finsupp.degree_eq_sum, Equiv.sum_comp] using hd
      have hEq := DFunLike.congr_fun hpq ⟨μ, hμ_mem⟩
      rw [symmCoordMap_apply, symmCoordMap_apply] at hEq
      rw [coeff_eq_coeff_comp_perm hp_sym d π, coeff_eq_coeff_comp_perm hq_sym d π]
      exact hEq
    · have hgt : m < d.degree := Nat.lt_of_not_ge hd
      rw [coeff_eq_zero_of_totalDegree_lt_degree hp_deg hgt,
        coeff_eq_zero_of_totalDegree_lt_degree hq_deg hgt]
  · intro f
    let p : MvPolynomial (Fin k) R := ∑ μ : symmExponents k m, f μ • monomialSymm k R μ.1
    have hp_mem : p ∈ symmetricRestrictTotalDegree (Fin k) R m :=
      Submodule.sum_mem _ fun μ _ ↦ Submodule.smul_mem _ _
        (monomialSymm_mem_symmetricRestrictTotalDegree (mem_symmExponents_iff.mp μ.2).2)
    refine ⟨⟨p, hp_mem⟩, Finsupp.ext fun ν ↦ ?_⟩
    rw [symmCoordMap_apply]
    change (∑ μ : symmExponents k m, f μ • monomialSymm k R μ.1).coeff
      (Finsupp.equivFunOnFinite.symm ν.1) = f ν
    rw [coeff_sum]
    refine (Finset.sum_eq_single ν (fun μ _ hne ↦ ?_)
      (fun hν ↦ absurd (Finset.mem_univ ν) hν)).trans ?_
    · rw [coeff_smul, coeff_monomialSymm_of_antitone (mem_symmExponents_iff.mp μ.2).1
        (mem_symmExponents_iff.mp ν.2).1, ite_eq_right (fun h ↦ hne (Subtype.ext h)), smul_zero]
    · rw [coeff_smul, coeff_monomialSymm_of_antitone (mem_symmExponents_iff.mp ν.2).1
        (mem_symmExponents_iff.mp ν.2).1, ite_eq_left rfl, smul_eq_mul, mul_one]

/-- The monomial symmetric `R`-basis of `symmetricRestrictTotalDegree (Fin k) R m`, indexed by
non-increasing exponent tuples of coordinate sum at most `m`. -/
@[expose] noncomputable def symmRestrictTotalDegreeBasis (m : ℕ) :
    Module.Basis (symmExponents k m) R (symmetricRestrictTotalDegree (Fin k) R m) :=
  Module.Basis.ofRepr (LinearEquiv.ofBijective (symmCoordMap k R m) (symmCoordMap_bijective k R m))

variable {k R}

@[simp]
theorem symmRestrictTotalDegreeBasis_repr_apply (m : ℕ)
    (p : symmetricRestrictTotalDegree (Fin k) R m) (μ : symmExponents k m) :
    (symmRestrictTotalDegreeBasis k R m).repr p μ =
      (p : MvPolynomial (Fin k) R).coeff (Finsupp.equivFunOnFinite.symm μ.1) := by
  have h : (symmRestrictTotalDegreeBasis k R m).repr p = symmCoordMap k R m p :=
    LinearEquiv.ofBijective_apply (f := symmCoordMap k R m)
      (hf := symmCoordMap_bijective k R m) p
  rw [h, symmCoordMap_apply]

@[simp]
theorem coe_symmRestrictTotalDegreeBasis (m : ℕ) (μ : symmExponents k m) :
    ((symmRestrictTotalDegreeBasis k R m μ : symmetricRestrictTotalDegree (Fin k) R m) :
      MvPolynomial (Fin k) R) = monomialSymm k R μ.1 := by
  have hmem := monomialSymm_mem_symmetricRestrictTotalDegree (R := R)
    (mem_symmExponents_iff.mp μ.2).2
  have hrepr : (symmRestrictTotalDegreeBasis k R m).repr (symmRestrictTotalDegreeBasis k R m μ) =
      (symmRestrictTotalDegreeBasis k R m).repr ⟨monomialSymm k R μ.1, hmem⟩ := by
    refine (Module.Basis.repr_self _ μ).trans (Finsupp.ext fun ν ↦ ?_).symm
    rw [symmRestrictTotalDegreeBasis_repr_apply,
      coeff_monomialSymm_of_antitone (mem_symmExponents_iff.mp μ.2).1
        (mem_symmExponents_iff.mp ν.2).1, Finsupp.single_apply]
    exact if_congr Subtype.ext_iff.symm rfl rfl
  exact congrArg Subtype.val ((symmRestrictTotalDegreeBasis k R m).repr.injective hrepr)

end CommSemiring

/-- `symmetricRestrictTotalDegree (Fin k) R m` is a free `R`-module. -/
instance symmetricRestrictTotalDegree_moduleFree (k : ℕ) (R : Type*) [CommSemiring R] (m : ℕ) :
    Module.Free R (symmetricRestrictTotalDegree (Fin k) R m) :=
  Module.Free.of_basis (symmRestrictTotalDegreeBasis k R m)

/-- Over any commutative semiring `R` and finite variable set `σ`, the bounded-degree symmetric
polynomial submodule `symmetricRestrictTotalDegree σ R m` is a finite `R`-module. -/
instance symmetricRestrictTotalDegree_moduleFinite (σ : Type*) [Finite σ] (R : Type*)
    [CommSemiring R] (m : ℕ) :
    Module.Finite R (symmetricRestrictTotalDegree σ R m) := by
  classical
  let _ := Fintype.ofFinite σ
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  have hfin : Module.Finite R (symmetricRestrictTotalDegree (Fin (Fintype.card σ)) R m) :=
    Module.Finite.of_basis (symmRestrictTotalDegreeBasis (Fintype.card σ) R m)
  exact Module.Finite.equiv (renameSymmetricRestrictTotalDegree e m).symm

/-- The rank of `symmetricRestrictTotalDegree (Fin k) R m` equals the number of non-increasing
`k`-tuples of natural numbers with sum at most `m`. -/
theorem finrank_symmetricRestrictTotalDegree (k : ℕ) (R : Type*) [CommSemiring R]
    [StrongRankCondition R] (m : ℕ) :
    Module.finrank R (symmetricRestrictTotalDegree (Fin k) R m) = (symmExponents k m).card := by
  rw [Module.finrank_eq_nat_card_basis (symmRestrictTotalDegreeBasis k R m),
    Nat.card_eq_fintype_card, Fintype.card_coe]

/-- For any finite variable set `σ`, the rank of `symmetricRestrictTotalDegree σ R m` equals
`(symmExponents (Fintype.card σ) m).card`. -/
theorem finrank_symmetricRestrictTotalDegree_fintype (σ : Type*) [Fintype σ] (R : Type*)
    [CommSemiring R] [StrongRankCondition R] (m : ℕ) :
    Module.finrank R (symmetricRestrictTotalDegree σ R m) =
      (symmExponents (Fintype.card σ) m).card := by
  rw [(renameSymmetricRestrictTotalDegree (R := R) (Fintype.equivFin σ) m).finrank_eq,
    finrank_symmetricRestrictTotalDegree]

end MonomialSymmBasis

/-! ### 3. Szekeres Restricted-Partition Bounds and Asymptotics -/

section SzekeresAsymptotics

private def weakCompositions (k m : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.Iic m).filter fun a ↦ ∑ i, a i ≤ m

private lemma mem_weakCompositions_iff {k m : ℕ} {a : Fin k → ℕ} :
    a ∈ weakCompositions k m ↔ ∑ i, a i ≤ m := by
  simp only [weakCompositions, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic,
    and_iff_right_iff_imp]
  intro h i
  exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans h

private lemma card_weakCompositions (k m : ℕ) :
    (weakCompositions k m).card = (m + k).choose k := by
  classical
  let s : Finset (Fin k →₀ ℕ) :=
    (Finset.range (m + 1)).biUnion ((Finset.univ : Finset (Fin k)).finsuppAntidiag ·)
  have hbij : (weakCompositions k m).card = s.card := by
    refine Finset.card_bij (fun a _ ↦ Finsupp.equivFunOnFinite.symm a) ?_ ?_ ?_
    · intro a ha
      rw [mem_weakCompositions_iff] at ha
      rw [Finset.mem_biUnion]
      refine ⟨∑ i, a i, Finset.mem_range.mpr (Nat.lt_succ_of_le ha), ?_⟩
      rw [Finset.mem_finsuppAntidiag]
      exact ⟨by simp, fun _ _ ↦ Finset.mem_univ _⟩
    · intro a _ b _ hab
      exact Finsupp.equivFunOnFinite.symm.injective hab
    · intro d hd
      rw [Finset.mem_biUnion] at hd
      rcases hd with ⟨r, hr, hdr⟩
      rw [Finset.mem_finsuppAntidiag] at hdr
      refine ⟨d, mem_weakCompositions_iff.mpr ?_, Finsupp.equivFunOnFinite.symm_apply_apply d⟩
      have hsum : ∑ i, d i = r := by simpa [Finsupp.sum_fintype] using hdr.1
      rw [hsum]
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [hbij, Finset.card_biUnion]
  · simp [Finset.card_finsuppAntidiag_nat_eq_multichoose, Nat.sum_range_multichoose]
  · intro r _ t _ hrt
    refine Finset.disjoint_left.mpr fun d hdr hdt ↦ hrt ?_
    rw [Finset.mem_finsuppAntidiag] at hdr hdt
    exact hdr.1.symm.trans hdt.1

/-- Combinatorial lower bound (Szekeres): `(m + k).choose k ≤ k! * (symmExponents k m).card`. -/
theorem choose_le_factorial_mul_card_symmExponents (k m : ℕ) :
    (m + k).choose k ≤ k.factorial * (symmExponents k m).card := by
  classical
  let f : (Fin k → ℕ) → (Fin k → ℕ) := fun a ↦ a ∘ Tuple.sortDesc a
  have hmaps : Set.MapsTo f (weakCompositions k m) (symmExponents k m) := by
    intro a ha
    rw [Finset.mem_coe, mem_weakCompositions_iff] at ha
    rw [Finset.mem_coe, mem_symmExponents_iff]
    refine ⟨Tuple.antitone_sortDesc a, ?_⟩
    simpa [f, Equiv.sum_comp] using ha
  have hfib : ∀ μ ∈ symmExponents k m,
      ((weakCompositions k m).filter fun a ↦ f a = μ).card ≤ k.factorial := by
    intro μ _
    have hsub : ((weakCompositions k m).filter fun a ↦ f a = μ) ⊆
        (Finset.univ : Finset (Perm (Fin k))).image (fun π : Perm (Fin k) ↦ μ ∘ π) := by
      intro a ha
      rw [Finset.mem_filter] at ha
      rw [Finset.mem_image]
      refine ⟨(Tuple.sortDesc a).symm, Finset.mem_univ _, ?_⟩
      funext i
      rw [← ha.2]
      simp [f]
    calc
      ((weakCompositions k m).filter fun a ↦ f a = μ).card ≤
          ((Finset.univ : Finset (Perm (Fin k))).image (fun π : Perm (Fin k) ↦ μ ∘ π)).card :=
        Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Perm (Fin k))).card := Finset.card_image_le
      _ = k.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  calc
    (m + k).choose k = (weakCompositions k m).card := (card_weakCompositions k m).symm
    _ = ∑ μ ∈ symmExponents k m,
        ((weakCompositions k m).filter fun a ↦ f a = μ).card :=
      Finset.card_eq_sum_card_fiberwise (fun a ha ↦ hmaps ha)
    _ ≤ ∑ _ ∈ symmExponents k m, k.factorial := Finset.sum_le_sum hfib
    _ = k.factorial * (symmExponents k m).card := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Real lower bound for `(symmExponents k m).card`:
`((m + k).choose k : ℝ) / (k! : ℝ) ≤ (symmExponents k m).card`. -/
theorem choose_div_factorial_le_card_symmExponents (k m : ℕ) :
    ((m + k).choose k : ℝ) / (k.factorial : ℝ) ≤ ((symmExponents k m).card : ℝ) := by
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_iff₀ hfac, mul_comm]
  exact_mod_cast choose_le_factorial_mul_card_symmExponents k m

private lemma sum_fin_sub_one_sub (k : ℕ) :
    ∑ i : Fin k, (k - 1 - (i : ℕ)) = k * (k - 1) / 2 := by
  have hrev : ∑ i : Fin k, (k - 1 - (i : ℕ)) = ∑ i : Fin k, (i : ℕ) := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_
    change k - 1 - (i : ℕ) = (i.rev : ℕ)
    rw [Fin.val_rev]
    omega
  rw [hrev, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i) k, Finset.sum_range_id]

/-- Combinatorial upper bound (Szekeres):
`k! * (symmExponents k m).card ≤ (m + k * (k - 1) / 2 + k).choose k`. -/
theorem factorial_mul_card_symmExponents_le_choose (k m : ℕ) :
    k.factorial * (symmExponents k m).card ≤ (m + k * (k - 1) / 2 + k).choose k := by
  let shift : (Fin k → ℕ) → (Fin k → ℕ) := fun μ i ↦ μ i + (k - 1 - (i : ℕ))
  let Φ : Perm (Fin k) × (Fin k → ℕ) → (Fin k → ℕ) := fun p ↦ shift p.2 ∘ p.1
  let dom : Finset (Perm (Fin k) × (Fin k → ℕ)) :=
    (Finset.univ : Finset (Perm (Fin k))) ×ˢ symmExponents k m
  have hstrict : ∀ μ : Fin k → ℕ, Antitone μ → StrictAnti (shift μ) := by
    intro μ hμ i j hij
    have h1 : μ j ≤ μ i := hμ hij.le
    have h2 : k - 1 - (j : ℕ) < k - 1 - (i : ℕ) := by omega
    exact add_lt_add_of_le_of_lt h1 h2
  have hinj : Set.InjOn Φ dom := by
    rintro ⟨π₁, μ₁⟩ h₁ ⟨π₂, μ₂⟩ h₂ hEq
    have hμ₁ : Antitone μ₁ :=
      (mem_symmExponents_iff.mp (Finset.mem_product.mp (Finset.mem_coe.mp h₁)).2).1
    have hμ₂ : Antitone μ₂ :=
      (mem_symmExponents_iff.mp (Finset.mem_product.mp (Finset.mem_coe.mp h₂)).2).1
    have hs₁ : StrictAnti (shift μ₁) := hstrict μ₁ hμ₁
    have hs₂ : StrictAnti (shift μ₂) := hstrict μ₂ hμ₂
    have hcomp : shift μ₁ ∘ (π₂.symm.trans π₁) = shift μ₂ := by
      funext i
      simpa [Φ, Function.comp] using congrFun hEq (π₂.symm i)
    have hshift_eq : shift μ₁ = shift μ₂ := by
      have hu := Tuple.unique_antitone (f := shift μ₁) (σ := Equiv.refl (Fin k))
        (τ := π₂.symm.trans π₁) hs₁.antitone (hcomp.symm ▸ hs₂.antitone)
      exact hu.trans hcomp
    have hμ_eq : μ₁ = μ₂ := by
      funext i
      exact Nat.add_right_cancel (congrFun hshift_eq i)
    subst hμ_eq
    exact Prod.ext (Equiv.ext fun i ↦ hs₁.injective (congrFun hEq i)) rfl
  have hmaps : Set.MapsTo Φ dom (weakCompositions k (m + k * (k - 1) / 2)) := by
    rintro ⟨π, μ⟩ hmem
    have hprod := Finset.mem_product.mp (Finset.mem_coe.mp hmem)
    rw [Finset.mem_coe, mem_weakCompositions_iff]
    have hsum_μ : ∑ i, μ i ≤ m := (mem_symmExponents_iff.mp hprod.2).2
    have hsum : ∑ i, Φ (π, μ) i = ∑ i, μ i + k * (k - 1) / 2 := by
      calc
        ∑ i, shift μ (π i) = ∑ i, shift μ i := Equiv.sum_comp π (shift μ)
        _ = ∑ i, μ i + ∑ i : Fin k, (k - 1 - (i : ℕ)) := Finset.sum_add_distrib
        _ = ∑ i, μ i + k * (k - 1) / 2 := by rw [sum_fin_sub_one_sub]
    rw [hsum]
    exact Nat.add_le_add_right hsum_μ _
  calc
    k.factorial * (symmExponents k m).card = dom.card := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    _ ≤ (weakCompositions k (m + k * (k - 1) / 2)).card :=
      Finset.card_le_card_of_injOn Φ hmaps hinj
    _ = (m + k * (k - 1) / 2 + k).choose k := card_weakCompositions k (m + k * (k - 1) / 2)

/-- Real upper bound for `(symmExponents k m).card`:
`(symmExponents k m).card ≤ ((m + k * (k - 1) / 2 + k).choose k : ℝ) / (k! : ℝ)`. -/
theorem card_symmExponents_le_choose_div_factorial (k m : ℕ) :
    ((symmExponents k m).card : ℝ) ≤
      ((m + k * (k - 1) / 2 + k).choose k : ℝ) / (k.factorial : ℝ) := by
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [le_div_iff₀ hfac, mul_comm]
  exact_mod_cast factorial_mul_card_symmExponents_le_choose k m

private lemma cast_descFactorial_eq_prod_sub (n k : ℕ) :
    ((n.descFactorial k : ℕ) : ℝ) = ∏ j ∈ Finset.range k, ((n : ℝ) - (j : ℝ)) := by
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  by_cases hkn : k ≤ n
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    exact Nat.cast_sub ((Finset.mem_range.mp hj).trans_le hkn).le
  · have hlt : n < k := Nat.lt_of_not_ge hkn
    have h1 : ∏ j ∈ Finset.range k, ((n - j : ℕ) : ℝ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (by simp)
    have h2 : ∏ j ∈ Finset.range k, ((n : ℝ) - (j : ℝ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (by simp)
    rw [h1, h2]

private lemma exists_abs_prod_add_sub_pow_le (k : ℕ) (a : ℕ → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      |∏ j ∈ Finset.range k, (x + a j) - x ^ k| ≤ C * x ^ (k - 1) := by
  induction k with
  | zero => exact ⟨0, le_rfl, fun x _ ↦ by simp⟩
  | succ k ih =>
    rcases ih with ⟨C, hC0, hC⟩
    cases k with
    | zero => exact ⟨|a 0|, abs_nonneg _, fun x _ ↦ by simp⟩
    | succ k' =>
      refine ⟨C * (1 + |a (k' + 1)|) + |a (k' + 1)|, by positivity, fun x hx ↦ ?_⟩
      have hx0 : 0 ≤ x := zero_le_one.trans hx
      have hdecomp : ∏ j ∈ Finset.range (k' + 2), (x + a j) - x ^ (k' + 2) =
          (∏ j ∈ Finset.range (k' + 1), (x + a j) - x ^ (k' + 1)) * (x + a (k' + 1)) +
            x ^ (k' + 1) * a (k' + 1) := by
        rw [Finset.prod_range_succ, pow_succ]
        ring
      have hxa : |x + a (k' + 1)| ≤ (1 + |a (k' + 1)|) * x := by
        calc
          |x + a (k' + 1)| ≤ |x| + |a (k' + 1)| := abs_add_le _ _
          _ = x + |a (k' + 1)| := by rw [abs_of_nonneg hx0]
          _ ≤ x + |a (k' + 1)| * x := by
            gcongr; exact le_mul_of_one_le_right (abs_nonneg _) hx
          _ = (1 + |a (k' + 1)|) * x := by ring
      calc
        |∏ j ∈ Finset.range (k' + 2), (x + a j) - x ^ (k' + 2)|
            ≤ |(∏ j ∈ Finset.range (k' + 1), (x + a j) - x ^ (k' + 1)) * (x + a (k' + 1))| +
                |x ^ (k' + 1) * a (k' + 1)| := by
          rw [hdecomp]; exact abs_add_le _ _
        _ = |∏ j ∈ Finset.range (k' + 1), (x + a j) - x ^ (k' + 1)| * |x + a (k' + 1)| +
              x ^ (k' + 1) * |a (k' + 1)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hx0 _)]
        _ ≤ (C * x ^ k') * ((1 + |a (k' + 1)|) * x) + x ^ (k' + 1) * |a (k' + 1)| := by
          gcongr; exact hC x hx
        _ = (C * (1 + |a (k' + 1)|) + |a (k' + 1)|) * x ^ (k' + 1) := by
          rw [pow_succ]; ring

private lemma exists_abs_choose_div_factorial_sub_le (k c : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m →
      |((m + c).choose k : ℝ) / (k.factorial : ℝ) -
        (m : ℝ) ^ k / ((k.factorial : ℝ) ^ 2)| ≤ C * (m : ℝ) ^ (k - 1) := by
  rcases exists_abs_prod_add_sub_pow_le k (fun j ↦ (c : ℝ) - (j : ℝ)) with ⟨C, hC0, hC⟩
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) ^ 2 :=
    sq_pos_of_pos (by exact_mod_cast Nat.factorial_pos k)
  refine ⟨C / ((k.factorial : ℝ) ^ 2), by positivity, fun m hm ↦ ?_⟩
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hchoose : ((m + c).choose k : ℝ) / (k.factorial : ℝ) =
      (∏ j ∈ Finset.range k, ((m : ℝ) + ((c : ℝ) - (j : ℝ)))) / ((k.factorial : ℝ) ^ 2) := by
    have hdesc : ((k.factorial : ℝ) * ((m + c).choose k : ℝ)) =
        ∏ j ∈ Finset.range k, ((m : ℝ) + ((c : ℝ) - (j : ℝ))) := by
      have h1 : ((k.factorial * (m + c).choose k : ℕ) : ℝ) =
          (((m + c).descFactorial k : ℕ) : ℝ) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
      rw [Nat.cast_mul] at h1
      rw [h1, cast_descFactorial_eq_prod_sub]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Nat.cast_add]; ring
    have hfac_ne : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    rw [← hdesc, sq, mul_div_mul_left _ _ hfac_ne]
  rw [hchoose, ← sub_div, abs_div, abs_of_pos hfac_pos, div_le_iff₀ hfac_pos]
  calc
    |∏ j ∈ Finset.range k, ((m : ℝ) + ((c : ℝ) - (j : ℝ))) - (m : ℝ) ^ k|
        ≤ C * (m : ℝ) ^ (k - 1) := hC (m : ℝ) hm1
    _ = C / ((k.factorial : ℝ) ^ 2) * (m : ℝ) ^ (k - 1) * ((k.factorial : ℝ) ^ 2) := by
      field_simp [hfac_pos.ne']

/-- Quantitative `O(m^{k - 1})` asymptotic expansion for `(symmExponents k m).card`:
there exists `C : ℝ` such that for all `m ≥ 1`,
`|(symmExponents k m).card - m ^ k / (k!) ^ 2| ≤ C * m ^ (k - 1)`. -/
theorem exists_abs_card_symmExponents_sub_le (k : ℕ) :
    ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m →
      |((symmExponents k m).card : ℝ) - (m : ℝ) ^ k / ((k.factorial : ℝ) ^ 2)| ≤
        C * (m : ℝ) ^ (k - 1) := by
  rcases exists_abs_choose_div_factorial_sub_le k k with ⟨C₁, -, hC₁⟩
  rcases exists_abs_choose_div_factorial_sub_le k (k * (k - 1) / 2 + k) with ⟨C₂, -, hC₂⟩
  refine ⟨max C₁ C₂, fun m hm ↦ ?_⟩
  have hlo : ((m + k).choose k : ℝ) / (k.factorial : ℝ) ≤ ((symmExponents k m).card : ℝ) :=
    choose_div_factorial_le_card_symmExponents k m
  have hhi : ((symmExponents k m).card : ℝ) ≤
      ((m + (k * (k - 1) / 2 + k)).choose k : ℝ) / (k.factorial : ℝ) := by
    simpa [Nat.add_assoc] using card_symmExponents_le_choose_div_factorial k m
  have h1 := abs_le.mp (hC₁ m hm)
  have h2 := abs_le.mp (hC₂ m hm)
  rw [abs_le]
  constructor
  · have hle : -(max C₁ C₂ * (m : ℝ) ^ (k - 1)) ≤ -(C₁ * (m : ℝ) ^ (k - 1)) := by
      gcongr; exact le_max_left _ _
    linarith
  · have hle : C₂ * (m : ℝ) ^ (k - 1) ≤ max C₁ C₂ * (m : ℝ) ^ (k - 1) := by
      gcongr; exact le_max_right _ _
    linarith

/-- Quantitative `O(m^{k - 1})` asymptotic expansion for the rank of
`symmetricRestrictTotalDegree (Fin k) R m`. -/
theorem exists_abs_finrank_symmetricRestrictTotalDegree_sub_le (k : ℕ) (R : Type*)
    [CommSemiring R] [StrongRankCondition R] :
    ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m →
      |(Module.finrank R (symmetricRestrictTotalDegree (Fin k) R m) : ℝ) -
        (m : ℝ) ^ k / ((k.factorial : ℝ) ^ 2)| ≤ C * (m : ℝ) ^ (k - 1) := by
  simpa only [finrank_symmetricRestrictTotalDegree] using exists_abs_card_symmExponents_sub_le k

/-- Asymptotic formula for the number of non-increasing `k`-tuples of sum at most `m`:
`(symmExponents k m).card / (m ^ k / (k!) ^ 2) → 1` as `m → ∞`. -/
theorem tendsto_card_symmExponents_asymptotic (k : ℕ) :
    Filter.Tendsto
      (fun m : ℕ ↦ ((symmExponents k m).card : ℝ) / ((m : ℝ) ^ k / ((k.factorial : ℝ) ^ 2)))
      Filter.atTop (nhds 1) := by
  cases k with
  | zero =>
    have hcard : ∀ m : ℕ, (symmExponents 0 m).card = 1 := fun m ↦ by
      have h : symmExponents 0 m = {Fin.elim0} := by
        ext μ
        simp only [mem_symmExponents_iff, Finset.mem_singleton]
        constructor
        · intro _; funext i; exact Fin.elim0 i
        · rintro rfl; exact ⟨fun i _ _ ↦ Fin.elim0 i, by simp⟩
      rw [h, Finset.card_singleton]
    simp [hcard]
  | succ k =>
    rcases exists_abs_card_symmExponents_sub_le (k + 1) with ⟨C, hC⟩
    have hfac_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) ^ 2 :=
      sq_pos_of_pos (by exact_mod_cast Nat.factorial_pos (k + 1))
    let err : ℕ → ℝ := fun m ↦ |C| * ((k + 1).factorial : ℝ) ^ 2 * ((m : ℝ)⁻¹)
    have h0 : Filter.Tendsto err Filter.atTop (nhds 0) := by
      simpa [err] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
        (|C| * ((k + 1).factorial : ℝ) ^ 2)
    have hneg0 : Filter.Tendsto (fun m : ℕ ↦ -err m) Filter.atTop (nhds 0) := by
      simpa using h0.neg
    have hbound : ∀ᶠ m : ℕ in Filter.atTop,
        |((symmExponents (k + 1) m).card : ℝ) /
            ((m : ℝ) ^ (k + 1) / (((k + 1).factorial : ℝ) ^ 2)) - 1| ≤ err m := by
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hm
      have hT_pos : (0 : ℝ) < (m : ℝ) ^ (k + 1) / (((k + 1).factorial : ℝ) ^ 2) := by positivity
      have hT_ne : (m : ℝ) ^ (k + 1) / (((k + 1).factorial : ℝ) ^ 2) ≠ 0 := hT_pos.ne'
      rw [show ((symmExponents (k + 1) m).card : ℝ) /
            ((m : ℝ) ^ (k + 1) / (((k + 1).factorial : ℝ) ^ 2)) - 1 =
          (((symmExponents (k + 1) m).card : ℝ) -
            (m : ℝ) ^ (k + 1) / (((k + 1).factorial : ℝ) ^ 2)) /
            ((m : ℝ) ^ (k + 1) / (((k + 1).factorial : ℝ) ^ 2)) by field_simp [hT_ne],
        abs_div, abs_of_pos hT_pos]
      calc
        |((symmExponents (k + 1) m).card : ℝ) -
            (m : ℝ) ^ (k + 1) / (((k + 1).factorial : ℝ) ^ 2)| /
            ((m : ℝ) ^ (k + 1) / (((k + 1).factorial : ℝ) ^ 2))
            ≤ (C * (m : ℝ) ^ k) / ((m : ℝ) ^ (k + 1) / (((k + 1).factorial : ℝ) ^ 2)) := by
          gcongr; simpa using hC m hm
        _ ≤ (|C| * (m : ℝ) ^ k) / ((m : ℝ) ^ (k + 1) / (((k + 1).factorial : ℝ) ^ 2)) := by
          gcongr; exact le_abs_self C
        _ = err m := by
          dsimp only [err]; rw [pow_succ]; field_simp [hm_pos.ne', hfac_pos.ne']
    have hsub : Filter.Tendsto
        (fun m : ℕ ↦
          ((symmExponents (k + 1) m).card : ℝ) /
            ((m : ℝ) ^ (k + 1) / (((k + 1).factorial : ℝ) ^ 2)) - 1)
        Filter.atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg0 h0
        (hbound.mono fun _ h ↦ (abs_le.mp h).1) (hbound.mono fun _ h ↦ (abs_le.mp h).2)
    simpa using hsub.add_const (1 : ℝ)

/-- Asymptotic dimension of bounded-degree symmetric polynomials in `k` variables:
`finrank R (symmetricRestrictTotalDegree (Fin k) R m) ~ m ^ k / (k!) ^ 2` as `m → ∞`. -/
theorem tendsto_finrank_symmetricRestrictTotalDegree_asymptotic (k : ℕ) (R : Type*)
    [CommSemiring R] [StrongRankCondition R] :
    Filter.Tendsto
      (fun m : ℕ ↦
        (Module.finrank R (symmetricRestrictTotalDegree (Fin k) R m) : ℝ) /
          ((m : ℝ) ^ k / ((k.factorial : ℝ) ^ 2)))
      Filter.atTop (nhds 1) := by
  simpa only [finrank_symmetricRestrictTotalDegree] using tendsto_card_symmExponents_asymptotic k

end SzekeresAsymptotics

/-! ### 4. Elementary Symmetric Polynomial Degree Sandwich -/

section EsymmDegreeSandwich

private lemma aeval_esymm_injective (k : ℕ) (S : Type*) [CommRing S] :
    Function.Injective
      (aeval (R := S) fun i : Fin k ↦ esymm (Fin k) S ((i : ℕ) + 1)) := by
  have hfn : (aeval (R := S) (fun i : Fin k ↦ esymm (Fin k) S ((i : ℕ) + 1)) :
      MvPolynomial (Fin k) S → MvPolynomial (Fin k) S) =
      Subtype.val ∘ esymmAlgHom (Fin k) S k :=
    funext fun q ↦ (esymmAlgHom_apply q).symm
  rw [hfn]
  exact Subtype.val_injective.comp (esymmAlgHom_fin_injective S le_rfl)

/-- The `R`-submodule of symmetric polynomials in `Fin k` expressible as polynomials of total
degree at most `m` in the elementary symmetric polynomials `e_1, ..., e_k`. -/
@[expose] noncomputable def esymmImage (k : ℕ) (R : Type*) [CommSemiring R] (m : ℕ) :
    Submodule R (MvPolynomial (Fin k) R) :=
  (restrictTotalDegree (Fin k) R m).map
    (aeval (fun i : Fin k ↦ esymm (Fin k) R ((i : ℕ) + 1))).toLinearMap

/-- Definitional unfolding of `PaperLib.MvPolynomial.esymmImage`. -/
theorem esymmImage_def (k : ℕ) (R : Type*) [CommSemiring R] (m : ℕ) :
    esymmImage k R m =
      (restrictTotalDegree (Fin k) R m).map
        (aeval (fun i : Fin k ↦ esymm (Fin k) R ((i : ℕ) + 1))).toLinearMap :=
  rfl

/-- Membership characterization for `PaperLib.MvPolynomial.esymmImage`: `f` belongs to
`esymmImage k R m` iff it is the image of some `p : MvPolynomial (Fin k) R` with `p.totalDegree ≤ m`
under `e₁, ..., eₖ` evaluation. -/
theorem mem_esymmImage_iff {k m : ℕ} {R : Type*} [CommSemiring R] {f : MvPolynomial (Fin k) R} :
    f ∈ esymmImage k R m ↔
      ∃ p : MvPolynomial (Fin k) R, p.totalDegree ≤ m ∧
        aeval (fun i : Fin k ↦ esymm (Fin k) R ((i : ℕ) + 1)) p = f := by
  simp only [esymmImage_def, Submodule.mem_map, mem_restrictTotalDegree, AlgHom.toLinearMap_apply]

/-- `PaperLib.MvPolynomial.esymmImage` is monotone in the degree bound `m`. -/
@[gcongr]
theorem esymmImage_mono {k m n : ℕ} {R : Type*} [CommSemiring R] (h : m ≤ n) :
    esymmImage k R m ≤ esymmImage k R n := fun _ hf ↦ by
  rcases mem_esymmImage_iff.mp hf with ⟨p, hp, rfl⟩
  exact mem_esymmImage_iff.mpr ⟨p, hp.trans h, rfl⟩

/-- Substituting `e_1, ..., e_k` into `p` yields a polynomial whose total degree is bounded above
by the `(1, 2, ..., k)`-weighted total degree of `p`. -/
theorem totalDegree_aeval_esymm_le_weightedTotalDegree {k : ℕ} {R : Type*} [CommSemiring R]
    (p : MvPolynomial (Fin k) R) :
    (aeval (fun i : Fin k ↦ esymm (Fin k) R ((i : ℕ) + 1)) p).totalDegree ≤
      p.weightedTotalDegree (fun i : Fin k ↦ (i : ℕ) + 1) := by
  let w : Fin k → ℕ := fun i ↦ (i : ℕ) + 1
  let e : Fin k → MvPolynomial (Fin k) R := fun i ↦ esymm (Fin k) R (w i)
  have he : ∀ i : Fin k, (e i).IsHomogeneous (w i) := fun i ↦ isHomogeneous_esymm (w i)
  conv_lhs => rw [p.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd ↦ ?_)
  have hhom : (aeval e (monomial d (p.coeff d))).IsHomogeneous (Finsupp.weight w d) :=
    (isWeightedHomogeneous_monomial w d (p.coeff d) rfl).aeval he
  change (aeval e (monomial d (p.coeff d))).totalDegree ≤ p.weightedTotalDegree w
  by_cases h0 : aeval e (monomial d (p.coeff d)) = 0
  · rw [h0, totalDegree_zero]
    exact Nat.zero_le _
  · exact (hhom.totalDegree h0).le.trans (le_weightedTotalDegree w hd)

/-- Upper inclusion of the elementary symmetric degree sandwich: every polynomial of total degree
at most `m` in `e_1, ..., e_k` is symmetric of ordinary total degree at most `k * m`. -/
theorem esymmImage_le_symmetricRestrictTotalDegree (k : ℕ) (R : Type*) [CommSemiring R] (m : ℕ) :
    esymmImage k R m ≤ symmetricRestrictTotalDegree (Fin k) R (k * m) := by
  intro f hf
  rcases mem_esymmImage_iff.mp hf with ⟨p, hp, rfl⟩
  rw [mem_symmetricRestrictTotalDegree_iff]
  refine ⟨?_, ?_⟩
  · rw [← esymmAlgHom_apply]
    exact (esymmAlgHom (Fin k) R k p).2
  · refine (totalDegree_aeval_esymm_le_weightedTotalDegree p).trans ?_
    refine Finset.sup_le fun d hd ↦ ?_
    have hweight : Finsupp.weight (fun i : Fin k ↦ (i : ℕ) + 1) d ≤ k * d.degree := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
        Finsupp.degree_eq_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_right (d i) i.2
    have hd_le : d.degree ≤ m := by
      rw [Finsupp.degree_eq_sum, ← Finsupp.sum_fintype d (fun _ e ↦ e) (fun _ ↦ rfl)]
      exact (le_totalDegree hd).trans hp
    exact hweight.trans (Nat.mul_le_mul_left k hd_le)

/-- Over any commutative ring `S`, the ordinary total degree of `p(e_1, ..., e_k)` equals the
exact `(1, 2, ..., k)`-weighted total degree of `p`. -/
theorem totalDegree_aeval_esymm_eq_weightedTotalDegree {k : ℕ} {S : Type*} [CommRing S]
    (p : MvPolynomial (Fin k) S) :
    (aeval (fun i : Fin k ↦ esymm (Fin k) S ((i : ℕ) + 1)) p).totalDegree =
      p.weightedTotalDegree (fun i : Fin k ↦ (i : ℕ) + 1) := by
  let w : Fin k → ℕ := fun i ↦ (i : ℕ) + 1
  let e : Fin k → MvPolynomial (Fin k) S := fun i ↦ esymm (Fin k) S (w i)
  have he : ∀ i : Fin k, (e i).IsHomogeneous (w i) := fun i ↦ isHomogeneous_esymm (w i)
  refine le_antisymm (totalDegree_aeval_esymm_le_weightedTotalDegree p) ?_
  refine Finset.sup_le fun d hd ↦ ?_
  by_contra hnot
  have hlt : (aeval e p).totalDegree < Finsupp.weight w d := Nat.lt_of_not_ge hnot
  have hzero : homogeneousComponent (Finsupp.weight w d) (aeval e p) = 0 :=
    homogeneousComponent_eq_zero (Finsupp.weight w d) (aeval e p) hlt
  have hcomp : aeval e (weightedHomogeneousComponent w (Finsupp.weight w d) p) = 0 := by
    rw [← weightedHomogeneousComponent_aeval (v := 1) he p (Finsupp.weight w d)]
    exact hzero
  have hw0 : weightedHomogeneousComponent w (Finsupp.weight w d) p = 0 :=
    aeval_esymm_injective k S (hcomp.trans (map_zero _).symm)
  have hcoeff := congrArg (fun q : MvPolynomial (Fin k) S ↦ q.coeff d) hw0
  rw [coeff_weightedHomogeneousComponent, ite_eq_left rfl] at hcoeff
  exact mem_support_iff.mp hd (by simpa using hcoeff)

/-- Lower inclusion of the elementary symmetric degree sandwich: every symmetric polynomial in
`Fin k` of ordinary total degree at most `m` lies in `esymmImage k S m`, i.e., is a polynomial
of total degree at most `m` in `e_1, ..., e_k`. -/
theorem symmetricRestrictTotalDegree_le_esymmImage (k : ℕ) (S : Type*) [CommRing S] (m : ℕ) :
    symmetricRestrictTotalDegree (Fin k) S m ≤ esymmImage k S m := by
  intro f hf
  obtain ⟨hf_sym, hf_deg⟩ := mem_symmetricRestrictTotalDegree_iff.mp hf
  obtain ⟨p, hp⟩ := (esymmAlgHom_fin_bijective S k).2 ⟨f, hf_sym⟩
  have hpf : aeval (fun i : Fin k ↦ esymm (Fin k) S ((i : ℕ) + 1)) p = f := by
    have hval := congrArg Subtype.val hp
    simpa [esymmAlgHom_apply] using hval
  rw [mem_esymmImage_iff]
  refine ⟨p, ?_, hpf⟩
  have hwt : p.weightedTotalDegree (fun i : Fin k ↦ (i : ℕ) + 1) ≤ m := by
    rw [← totalDegree_aeval_esymm_eq_weightedTotalDegree, hpf]
    exact hf_deg
  refine Finset.sup_le fun d hd ↦ ?_
  have hle : (d.sum fun _ n ↦ n) ≤ Finsupp.weight (fun i : Fin k ↦ (i : ℕ) + 1) d := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.weight_apply,
      Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [smul_eq_mul]
    exact Nat.le_mul_of_pos_right (d i) (Nat.succ_pos _)
  exact hle.trans ((le_weightedTotalDegree _ hd).trans hwt)

/-- Over any commutative ring `S` satisfying `StrongRankCondition`, the image `esymmImage k S m`
has rank `(m + k).choose k`. -/
theorem finrank_esymmImage (k : ℕ) (S : Type*) [CommRing S] [StrongRankCondition S] (m : ℕ) :
    Module.finrank S (esymmImage k S m) = (m + k).choose k := by
  let φ : MvPolynomial (Fin k) S →ₗ[S] MvPolynomial (Fin k) S :=
    (aeval (fun i : Fin k ↦ esymm (Fin k) S ((i : ℕ) + 1))).toLinearMap
  have hrange : LinearMap.range (φ.comp (restrictTotalDegree (Fin k) S m).subtype) =
      esymmImage k S m := by
    rw [LinearMap.range_comp, Submodule.range_subtype, esymmImage_def]
  rw [← hrange, ← (LinearEquiv.ofInjective (φ.comp (restrictTotalDegree (Fin k) S m).subtype)
    ((aeval_esymm_injective k S).comp Subtype.val_injective)).finrank_eq,
    TauCeti.finrank_restrictTotalDegree, Fintype.card_fin]

end EsymmDegreeSandwich

/-! ### 5. Concrete Values and Sharpness Witnesses -/

section Witnesses

/-- In two variables, there is `1` non-increasing exponent pair of sum at most `0`: `(0, 0)`. -/
theorem card_symmExponents_fin_two_zero : (symmExponents 2 0).card = 1 := by
  decide

/-- In two variables, there are `2` non-increasing exponent pairs of sum at most `1`:
`(0, 0)` and `(1, 0)`. -/
theorem card_symmExponents_fin_two_one : (symmExponents 2 1).card = 2 := by
  decide

/-- In two variables, there are `4` non-increasing exponent pairs of sum at most `2`:
`(0, 0)`, `(1, 0)`, `(2, 0)`, and `(1, 1)`. -/
theorem card_symmExponents_fin_two_two : (symmExponents 2 2).card = 4 := by
  decide

/-- Concrete rank witness: `finrank R (symmetricRestrictTotalDegree (Fin 2) R 0) = 1`. -/
theorem finrank_symmetricRestrictTotalDegree_fin_two_zero (R : Type*) [CommSemiring R]
    [StrongRankCondition R] :
    Module.finrank R (symmetricRestrictTotalDegree (Fin 2) R 0) = 1 := by
  rw [finrank_symmetricRestrictTotalDegree, card_symmExponents_fin_two_zero]

/-- Concrete rank witness: `finrank R (symmetricRestrictTotalDegree (Fin 2) R 1) = 2`. -/
theorem finrank_symmetricRestrictTotalDegree_fin_two_one (R : Type*) [CommSemiring R]
    [StrongRankCondition R] :
    Module.finrank R (symmetricRestrictTotalDegree (Fin 2) R 1) = 2 := by
  rw [finrank_symmetricRestrictTotalDegree, card_symmExponents_fin_two_one]

/-- Concrete rank witness: `finrank R (symmetricRestrictTotalDegree (Fin 2) R 2) = 4`. -/
theorem finrank_symmetricRestrictTotalDegree_fin_two_two (R : Type*) [CommSemiring R]
    [StrongRankCondition R] :
    Module.finrank R (symmetricRestrictTotalDegree (Fin 2) R 2) = 4 := by
  rw [finrank_symmetricRestrictTotalDegree, card_symmExponents_fin_two_two]

private lemma weightedTotalDegree_X_pow {k : ℕ} (R : Type*) [CommSemiring R] [Nontrivial R]
    (w : Fin k → ℕ) (i : Fin k) (m : ℕ) :
    ((X i ^ m : MvPolynomial (Fin k) R)).weightedTotalDegree w = m * w i := by
  classical
  rw [X_pow_eq_monomial]
  have hsupp : (monomial (Finsupp.single i m) (1 : R)).support = {Finsupp.single i m} := by
    rw [support_monomial, ite_eq_right one_ne_zero]
  rw [weightedTotalDegree, hsupp, Finset.sup_singleton, Finsupp.weight_apply,
    Finsupp.sum_single_index (by simp), smul_eq_mul]

/-- For `k ≥ 1`, the `m`-th power `e_k ^ m` of the top elementary symmetric polynomial lies in
`esymmImage k R m`. -/
theorem esymm_top_pow_mem_esymmImage {k : ℕ} (hk : 1 ≤ k) (R : Type*) [CommSemiring R] (m : ℕ) :
    esymm (Fin k) R k ^ m ∈ esymmImage k R m := by
  let lastIdx : Fin k := ⟨k - 1, by omega⟩
  rw [mem_esymmImage_iff]
  refine ⟨X lastIdx ^ m, ?_, ?_⟩
  · rw [X_pow_eq_monomial]
    exact (totalDegree_monomial_le _ _).trans (by simp)
  · rw [map_pow, aeval_X]
    congr 1
    exact congrArg (esymm (Fin k) R) (by simp only [lastIdx]; omega)

/-- For `k ≥ 1` over any nontrivial commutative ring `R`, `e_k ^ m` has exact total degree
`k * m`, showing that the upper degree bound `k * m` in
`esymmImage_le_symmetricRestrictTotalDegree` is sharp. -/
theorem totalDegree_esymm_top_pow {k : ℕ} (hk : 1 ≤ k) (R : Type*) [CommRing R] [Nontrivial R]
    (m : ℕ) :
    (esymm (Fin k) R k ^ m).totalDegree = k * m := by
  let lastIdx : Fin k := ⟨k - 1, by omega⟩
  have hval : aeval (fun i : Fin k ↦ esymm (Fin k) R ((i : ℕ) + 1))
      (X lastIdx ^ m : MvPolynomial (Fin k) R) = esymm (Fin k) R k ^ m := by
    rw [map_pow, aeval_X]
    congr 1
    exact congrArg (esymm (Fin k) R) (by simp only [lastIdx]; omega)
  rw [← hval, totalDegree_aeval_esymm_eq_weightedTotalDegree,
    weightedTotalDegree_X_pow R (fun i : Fin k ↦ (i : ℕ) + 1) lastIdx m, mul_comm]
  congr 1
  simp only [lastIdx]
  omega

/-- Sharpness witness for `k = 2`: over any nontrivial commutative ring `R`, `e_2 ^ m` lies in
`esymmImage 2 R m`, has exact total degree `2 * m`, and for `m ≥ 1` does not belong to
`symmetricRestrictTotalDegree (Fin 2) R (2 * m - 1)`. -/
theorem esymm_fin_two_pow_sharpness (R : Type*) [CommRing R] [Nontrivial R] (m : ℕ) :
    esymm (Fin 2) R 2 ^ m ∈ esymmImage 2 R m ∧
      (esymm (Fin 2) R 2 ^ m).totalDegree = 2 * m ∧
      (1 ≤ m → esymm (Fin 2) R 2 ^ m ∉ symmetricRestrictTotalDegree (Fin 2) R (2 * m - 1)) := by
  have hmem := esymm_top_pow_mem_esymmImage (k := 2) (by omega) R m
  have hdeg := totalDegree_esymm_top_pow (k := 2) (by omega) R m
  refine ⟨hmem, hdeg, fun hm hle ↦ ?_⟩
  have hle' := (mem_symmetricRestrictTotalDegree_iff.mp hle).2
  rw [hdeg] at hle'
  omega

/-- Sharpness witness for the lower inclusion `symmetricRestrictTotalDegree_le_esymmImage`: for
`k ≥ 1` and `m ≥ 1` over any nontrivial commutative ring `R`, `e_1 ^ m` lies in
`symmetricRestrictTotalDegree (Fin k) R m` but not in `esymmImage k R (m - 1)`. -/
theorem esymm_one_pow_sharpness {k : ℕ} (hk : 1 ≤ k) (R : Type*) [CommRing R] [Nontrivial R]
    {m : ℕ} (hm : 1 ≤ m) :
    esymm (Fin k) R 1 ^ m ∈ symmetricRestrictTotalDegree (Fin k) R m ∧
      esymm (Fin k) R 1 ^ m ∉ esymmImage k R (m - 1) := by
  classical
  let i0 : Fin k := ⟨0, hk⟩
  have hval : aeval (fun i : Fin k ↦ esymm (Fin k) R ((i : ℕ) + 1))
      (X i0 ^ m : MvPolynomial (Fin k) R) = esymm (Fin k) R 1 ^ m := by
    rw [map_pow, aeval_X]
  have hdeg : (esymm (Fin k) R 1 ^ m).totalDegree = m := by
    rw [← hval, totalDegree_aeval_esymm_eq_weightedTotalDegree,
      weightedTotalDegree_X_pow R (fun i : Fin k ↦ (i : ℕ) + 1) i0 m]
    simp [i0]
  have hsym : (esymm (Fin k) R 1 ^ m).IsSymmetric :=
    (symmetricSubalgebra (Fin k) R).pow_mem (esymm_isSymmetric (Fin k) R 1) m
  refine ⟨mem_symmetricRestrictTotalDegree_iff.mpr ⟨hsym, hdeg.le⟩, fun hmem ↦ ?_⟩
  rcases mem_esymmImage_iff.mp hmem with ⟨p, hp, hpeq⟩
  have hp_eq : p = X i0 ^ m := aeval_esymm_injective k R (hpeq.trans hval.symm)
  rw [hp_eq, X_pow_eq_monomial, totalDegree_monomial _ one_ne_zero] at hp
  simp only [Finsupp.sum_single_index] at hp
  omega

end Witnesses

end PaperLib.MvPolynomial
