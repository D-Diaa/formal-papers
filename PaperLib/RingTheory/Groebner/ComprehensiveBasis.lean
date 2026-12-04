/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Groebner.BlockElimination
public import PaperLib.RingTheory.Groebner.InitialIdealDim
public import PaperLib.RingTheory.Groebner.Schreyer.Syzygy
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Comprehensive Gröbner Systems, Degree-Bounded Syzygies, and Parameter Elimination

This module develops syzygy-module theory over polynomial rings (`MvPolynomial.syzygySubmodule`),
scalar-monomial generation as an `R`-vector space (`MvPolynomial.monomialGenSet`), finite
dimensionality and degree-compatible Gröbner basis generation for degree-bounded syzygies
(`MvPolynomial.syzygySubmoduleBound`), Cox–Little–O'Shea Ch. 5.3 Lemma 3.7 on ideal generator
change (`MvPolynomial.syzygySubmodule_eq_map_sup_span_one_sub_mul`), comprehensive Gröbner systems
(`MonomialOrder.IsComprehensiveGroebnerSystem`), branchwise syzygy conversion, and block
elimination for parameter-free syzygies under `topEquiv (m_τ.sumLex m_σ) ι`, together with
concrete separation witnesses over `ℚ`.

## Main declarations

- `MvPolynomial.syzygySubmodule`, `MvPolynomial.trivialSyzygy`, `MvPolynomial.monomialGenSet`,
  `MvPolynomial.syzygySubmodule_restrictScalars_eq_span_monomialGenSet`,
  `MvPolynomial.syzygySubmodule_eq_span_schreyerSyzygySet`: syzygy modules, trivial syzygies,
  Schreyer presentation, and scalar-monomial vector-space generation.
- `MvPolynomial.syzygySubmoduleBound`, `MvPolynomial.syzygySubmoduleBound_eq_span_deg`,
  `MonomialOrder.linearIndependent_of_pairwise_ne_moduleDegree`: finite-dimensionality and
  degree-compatible Gröbner bases for degree-bounded syzygies, plus leading-monomial linear
  independence.
- `MvPolynomial.mulVecFinsupp`, `MvPolynomial.syzygySubmodule_eq_map_sup_span_one_sub_mul`,
  `MvPolynomial.exists_syzygySubmodule_map_sup_inf_ker_lt`: syzygy conversion under ideal generator
  change and the missing-`ker` separation witness over `ℚ`.
- `MvPolynomial.specializeParam`, `MonomialOrder.IsComprehensiveGroebnerSystem`,
  `MonomialOrder.IsComprehensiveGroebnerSystem.span_specializeParam_eq`,
  `MonomialOrder.IsComprehensiveGroebnerSystem.syzygy_conversion_on_branch`,
  `MvPolynomial.isSemialgebraic_constructibleBranch`: parameter specialization, comprehensive
  Gröbner systems, branchwise syzygy conversion, and semialgebraic constructible branches.
- `MvPolynomial.mem_syzygySubmodule_mapRange_rename_inr_iff`,
  `MonomialOrder.IsModuleGroebnerBasis.comap_mapRange_topEquiv_sumLex`,
  `MonomialOrder.IsModuleGroebnerBasis.syzygySubmodule_comap_mapRange_topEquiv_sumLex`,
  `MonomialOrder.IsModuleGroebnerBasis.syzygySubmoduleBound_comap_mapRange_topEquiv_sumLex_eq_span`,
  `MonomialOrder.exists_not_comap_isModuleGroebnerBasis_potEquiv_sumLex`: block elimination for
  parameter-free syzygies under `topEquiv` and `potEquiv` separation witness.
-/

@[expose] public section

open scoped MonomialOrder

namespace MvPolynomial

open Finsupp Submodule MonomialOrder

/-! ### 1. Syzygy modules, trivial syzygies, and vector-space generation -/

section SyzygyModule

variable {σ ι R : Type*} [CommRing R]

/-- The syzygy submodule of `F : ι → MvPolynomial σ R`, consisting of all finitely supported
relations `∑ i, s i * F i = 0`. -/
noncomputable def syzygySubmodule (F : ι → MvPolynomial σ R) :
    Submodule (MvPolynomial σ R) (ι →₀ MvPolynomial σ R) :=
  LinearMap.ker (Finsupp.linearCombination (MvPolynomial σ R) F)

/-- Definitional unfolding of `MvPolynomial.syzygySubmodule`. -/
lemma syzygySubmodule_def (F : ι → MvPolynomial σ R) :
    syzygySubmodule F = LinearMap.ker (Finsupp.linearCombination (MvPolynomial σ R) F) := rfl

/-- Membership characterization for `MvPolynomial.syzygySubmodule`. -/
@[simp, grind =]
theorem mem_syzygySubmodule_iff {F : ι → MvPolynomial σ R} {s : ι →₀ MvPolynomial σ R} :
    s ∈ syzygySubmodule F ↔ Finsupp.linearCombination (MvPolynomial σ R) F s = 0 := Iff.rfl

/-- Sum-form membership characterization for `MvPolynomial.syzygySubmodule`. -/
theorem mem_syzygySubmodule_iff_sum {F : ι → MvPolynomial σ R} {s : ι →₀ MvPolynomial σ R} :
    s ∈ syzygySubmodule F ↔ s.sum (fun i p ↦ p * F i) = 0 := by
  simp [Finsupp.linearCombination_apply]

/-- Finite-sum membership characterization for `MvPolynomial.syzygySubmodule`. -/
theorem mem_syzygySubmodule_iff_fintype_sum [Fintype ι] {F : ι → MvPolynomial σ R}
    {s : ι →₀ MvPolynomial σ R} : s ∈ syzygySubmodule F ↔ ∑ i, s i * F i = 0 := by
  rw [mem_syzygySubmodule_iff_sum, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]

/-- The trivial (Koszul) syzygy `F j • single i 1 - F i • single j 1` for indices `i, j : ι`. -/
noncomputable def trivialSyzygy (F : ι → MvPolynomial σ R) (i j : ι) : ι →₀ MvPolynomial σ R :=
  F j • Finsupp.single i 1 - F i • Finsupp.single j 1

/-- Definitional unfolding of `MvPolynomial.trivialSyzygy`. -/
lemma trivialSyzygy_def (F : ι → MvPolynomial σ R) (i j : ι) :
    trivialSyzygy F i j = F j • Finsupp.single i 1 - F i • Finsupp.single j 1 := rfl

/-- The trivial syzygy on equal indices vanishes. -/
@[simp]
lemma trivialSyzygy_self (F : ι → MvPolynomial σ R) (i : ι) : trivialSyzygy F i i = 0 := by
  simp [trivialSyzygy_def]

/-- Swapping indices negates `trivialSyzygy`. -/
lemma trivialSyzygy_neg (F : ι → MvPolynomial σ R) (i j : ι) :
    -trivialSyzygy F i j = trivialSyzygy F j i := by simp [trivialSyzygy_def, neg_sub]

/-- Every trivial syzygy belongs to `syzygySubmodule F`. -/
theorem trivialSyzygy_mem_syzygySubmodule (F : ι → MvPolynomial σ R) (i j : ι) :
    trivialSyzygy F i j ∈ syzygySubmodule F := by
  rw [mem_syzygySubmodule_iff, trivialSyzygy_def, map_sub, map_smul, map_smul,
    Finsupp.linearCombination_single, Finsupp.linearCombination_single]
  simp [smul_eq_mul, mul_comm]

end SyzygyModule

section SchreyerBridge

private lemma moduleDegree_pot_unit {σ R : Type*} [CommSemiring R] (m : MonomialOrder σ)
    {p : MvPolynomial σ R} (hp : p ≠ 0)
    (hs0 : (Finsupp.single () p : Unit →₀ MvPolynomial σ R) ≠ 0) :
    moduleDegree (potEquiv m Unit) hs0 = (m.degree p, ()) := by
  rw [moduleDegree_eq_iff]
  refine ⟨?_, fun q hq ↦ ?_⟩
  · rw [mem_moduleSupport_iff, moduleCoeff_def, Finsupp.single_eq_same]
    exact mem_support_iff.1 (m.degree_mem_support hp)
  · rw [mem_moduleSupport_iff, moduleCoeff_def, Finsupp.single_eq_same] at hq
    exact potEquiv_le_iff.2 (Or.inr ⟨Subsingleton.elim _ _, m.le_degree (mem_support_iff.2 hq)⟩)

private lemma moduleLeadingTerm_pot_unit {σ R : Type*} [CommSemiring R] (m : MonomialOrder σ)
    (p : MvPolynomial σ R) :
    moduleLeadingTerm (potEquiv m Unit) (Finsupp.single () p) =
      Finsupp.single () (m.leadingTerm p) := by
  classical
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  have hs0 : (Finsupp.single () p : Unit →₀ MvPolynomial σ R) ≠ 0 := by
    simpa [Finsupp.single_eq_zero] using hp
  rw [moduleLeadingTerm_of_ne_zero hs0, moduleLeadingCoeff_of_ne_zero hs0,
    moduleDegree_pot_unit m hp hs0, moduleCoeff_def, Finsupp.single_eq_same, moduleMonomial_def,
    ← leadingCoeff, ← leadingTerm]

private lemma moduleLeadingCoeff_pot_unit {σ R : Type*} [CommSemiring R] (m : MonomialOrder σ)
    (p : MvPolynomial σ R) :
    moduleLeadingCoeff (potEquiv m Unit) (Finsupp.single () p) = m.leadingCoeff p := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  have hs0 : (Finsupp.single () p : Unit →₀ MvPolynomial σ R) ≠ 0 := by
    simpa [Finsupp.single_eq_zero] using hp
  rw [moduleLeadingCoeff_of_ne_zero hs0, moduleDegree_pot_unit m hp hs0, moduleCoeff_def,
    Finsupp.single_eq_same, leadingCoeff]

/-- Transfer of a scalar Gröbner basis `F : κ → MvPolynomial σ R` of `Ideal.span (Set.range F)` to a
`potEquiv m Unit`-module Gröbner basis of `Submodule.span _ (Set.range (single () ∘ F))`. -/
theorem isModuleGroebnerBasis_potEquiv_unit_of_isGroebnerBasis {σ κ R : Type*} [CommRing R]
    {m : MonomialOrder σ} {F : κ → MvPolynomial σ R}
    (hGB : m.IsGroebnerBasis (Set.range F) (Ideal.span (Set.range F))) :
    IsModuleGroebnerBasis (potEquiv m Unit) (Set.range fun k ↦ Finsupp.single () (F k))
      (Submodule.span (MvPolynomial σ R) (Set.range fun k ↦ Finsupp.single () (F k))) := by
  let e : (Unit →₀ MvPolynomial σ R) ≃ₗ[MvPolynomial σ R] MvPolynomial σ R :=
    Finsupp.uniqueLinearEquiv (MvPolynomial σ R) (MvPolynomial σ R) ()
  have he_symm (p : MvPolynomial σ R) : e.symm p = Finsupp.single () p := rfl
  have he_span :
      Submodule.span (MvPolynomial σ R) (Set.range fun k ↦ Finsupp.single () (F k)) =
        Submodule.map e.symm.toLinearMap (Ideal.span (Set.range F)) := by
    rw [Submodule.map_span, ← Set.range_comp]; rfl
  refine isModuleGroebnerBasis_iff.2 ⟨Submodule.subset_span, ?_⟩
  rw [he_span]
  have h1 : moduleLeadingTerm (potEquiv m Unit) ''
      (Submodule.map e.symm.toLinearMap (Ideal.span (Set.range F)) :
        Set (Unit →₀ MvPolynomial σ R)) =
      e.symm '' (m.leadingTerm '' (Ideal.span (Set.range F) : Set (MvPolynomial σ R))) := by
    ext v; simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_map, LinearEquiv.coe_coe,
      exists_exists_and_eq_and]
    exact ⟨fun ⟨p, hp, hv⟩ ↦ ⟨p, hp, by simp only [← hv, he_symm, moduleLeadingTerm_pot_unit]⟩,
      fun ⟨p, hp, hv⟩ ↦ ⟨p, hp, by simp only [← hv, he_symm, moduleLeadingTerm_pot_unit]⟩⟩
  have h2 : moduleLeadingTerm (potEquiv m Unit) ''
      (Set.range fun k ↦ Finsupp.single () (F k)) =
      e.symm '' (m.leadingTerm '' Set.range F) := by
    ext v; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by simp only [← hk, he_symm, moduleLeadingTerm_pot_unit]⟩,
      fun ⟨k, hk⟩ ↦ ⟨k, by simp only [← hk, he_symm, moduleLeadingTerm_pot_unit]⟩⟩
  have hs (S : Set (MvPolynomial σ R)) :
      Submodule.span (MvPolynomial σ R) (e.symm '' S) =
        Submodule.map e.symm.toLinearMap (Ideal.span S) := by rw [Submodule.map_span]; rfl
  rw [h1, h2, hs, hs, hGB.span_leadingTerm_image]

/-- **Schreyer's syzygy theorem for `MvPolynomial.syzygySubmodule`**: when `Set.range F` is an
`m`-Gröbner basis of `Ideal.span (Set.range F)` with nonzero generators having unit leading
coefficients, `schreyerSyzygySet` is a module Gröbner basis of `syzygySubmodule F` and spans it. -/
theorem syzygySubmodule_eq_span_schreyerSyzygySet {σ κ R : Type*} [CommRing R] [LinearOrder κ]
    [WellFoundedGT κ] {m : MonomialOrder σ} {F : κ → MvPolynomial σ R}
    (hF0 : ∀ k, F k ≠ 0) (hFu : ∀ k, IsUnit (m.leadingCoeff (F k)))
    (hGB : m.IsGroebnerBasis (Set.range F) (Ideal.span (Set.range F))) :
    let g : κ → Unit →₀ MvPolynomial σ R := fun k ↦ Finsupp.single () (F k)
    let hg0 : ∀ k, g k ≠ 0 := fun k h ↦ hF0 k (by simpa [g, Finsupp.single_eq_zero] using h)
    let hμ := isModuleMonomialOrder_potEquiv m Unit
    let hg := isModuleGroebnerBasis_potEquiv_unit_of_isGroebnerBasis hGB
    IsModuleGroebnerBasis (schreyerEquiv (potEquiv m Unit) hg0)
        (schreyerSyzygySet hμ hg hg0) (syzygySubmodule F) ∧
      syzygySubmodule F = Submodule.span (MvPolynomial σ R) (schreyerSyzygySet hμ hg hg0) := by
  intro g hg0 hμ hg
  have hgu : ∀ k, IsUnit (moduleLeadingCoeff (potEquiv m Unit) (g k)) := fun k ↦ by
    simpa only [g, moduleLeadingCoeff_pot_unit] using hFu k
  have hker : LinearMap.ker (Finsupp.linearCombination (MvPolynomial σ R) g) =
      syzygySubmodule F := by
    ext s; rw [LinearMap.mem_ker, mem_syzygySubmodule_iff]
    have hcomp : Finsupp.linearCombination (MvPolynomial σ R) g s =
        Finsupp.single () (Finsupp.linearCombination (MvPolynomial σ R) F s) := by
      ext u; simp [Finsupp.linearCombination_apply, g, Finsupp.sum_apply, smul_eq_mul]
    rw [hcomp, Finsupp.single_eq_zero]
  rw [← hker]
  exact ⟨isModuleGroebnerBasis_schreyerSyzygySet hμ hg hg0 hgu,
    ker_linearCombination_eq_span_schreyerSyzygySet hμ hg hg0 hgu⟩

end SchreyerBridge

section MonomialGenSet

variable {σ ι R : Type*}

/-- The set `{monomial α 1 • g | g ∈ G, α : σ →₀ ℕ}` generating `(span P G).restrictScalars R`. -/
def monomialGenSet [CommSemiring R] (G : Set (ι →₀ MvPolynomial σ R)) :
    Set (ι →₀ MvPolynomial σ R) :=
  {v | ∃ g ∈ G, ∃ α : σ →₀ ℕ, v = monomial α (1 : R) • g}

/-- Definitional unfolding of `MvPolynomial.monomialGenSet`. -/
lemma monomialGenSet_def [CommSemiring R] (G : Set (ι →₀ MvPolynomial σ R)) :
    monomialGenSet G = {v | ∃ g ∈ G, ∃ α : σ →₀ ℕ, v = monomial α (1 : R) • g} := rfl

/-- Membership characterization for `MvPolynomial.monomialGenSet`. -/
@[simp, grind =]
theorem mem_monomialGenSet_iff [CommSemiring R] {G : Set (ι →₀ MvPolynomial σ R)}
    {v : ι →₀ MvPolynomial σ R} :
    v ∈ monomialGenSet G ↔ ∃ g ∈ G, ∃ α : σ →₀ ℕ, v = monomial α (1 : R) • g := Iff.rfl

private lemma monomial_one_smul_mem_span_monomialGenSet [CommSemiring R]
    {G : Set (ι →₀ MvPolynomial σ R)} (α : σ →₀ ℕ) {x : ι →₀ MvPolynomial σ R}
    (hx : x ∈ Submodule.span R (monomialGenSet G)) :
    monomial α (1 : R) • x ∈ Submodule.span R (monomialGenSet G) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨g, hgG, β, rfl⟩ := hy
    rw [← mul_smul, monomial_mul_monomial, mul_one]
    exact Submodule.subset_span ⟨g, hgG, α + β, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ r hx

/-- Over any commutative semiring `R`, the `R`-restriction of scalars of
`Submodule.span (MvPolynomial σ R) G` equals `Submodule.span R (monomialGenSet G)`. -/
theorem restrictScalars_span_eq_span_monomialGenSet [CommSemiring R]
    (G : Set (ι →₀ MvPolynomial σ R)) :
    (Submodule.span (MvPolynomial σ R) G).restrictScalars R =
      Submodule.span R (monomialGenSet G) := by
  classical
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.2 ?_)
  · change x ∈ Submodule.span (MvPolynomial σ R) G at hx
    induction hx using Submodule.span_induction with
    | mem g hgG =>
      exact Submodule.subset_span ⟨g, hgG, 0, by simp [monomial_zero']⟩
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul p x _ hx =>
      have hp : p = ∑ α ∈ p.support, p.coeff α • monomial α (1 : R) := by
        conv_lhs => rw [p.as_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_eq_C_mul, C_mul_monomial, mul_one]
      rw [hp, Finset.sum_smul]
      exact Submodule.sum_mem _ fun α _ ↦ by
        rw [smul_assoc]
        exact Submodule.smul_mem _ (p.coeff α) (monomial_one_smul_mem_span_monomialGenSet α hx)
  · rintro _ ⟨g, hgG, α, rfl⟩; exact Submodule.smul_mem _ _ (Submodule.subset_span hgG)

/-- If `G` generates `syzygySubmodule F` as an `MvPolynomial σ K`-module, then `monomialGenSet G`
spans `syzygySubmodule F` over `K`. -/
theorem syzygySubmodule_restrictScalars_eq_span_monomialGenSet [CommRing R]
    {F : ι → MvPolynomial σ R} {G : Set (ι →₀ MvPolynomial σ R)}
    (hG : Submodule.span (MvPolynomial σ R) G = syzygySubmodule F) :
    (syzygySubmodule F).restrictScalars R = Submodule.span R (monomialGenSet G) := by
  rw [← hG, restrictScalars_span_eq_span_monomialGenSet]

/-- If `G` is a module Gröbner basis of `syzygySubmodule F` under a well-founded module monomial
order `μ`, then `monomialGenSet G` spans `(syzygySubmodule F).restrictScalars R`. -/
theorem syzygySubmodule_restrictScalars_eq_span_monomialGenSet_of_isModuleGroebnerBasis
    {Λ : Type*} [CommRing R] [LinearOrder Λ] [WellFoundedLT Λ] {μ : ((σ →₀ ℕ) × ι) ≃ Λ}
    (hμ : IsModuleMonomialOrder μ) {F : ι → MvPolynomial σ R} {G : Set (ι →₀ MvPolynomial σ R)}
    (hG : IsModuleGroebnerBasis μ G (syzygySubmodule F)) :
    (syzygySubmodule F).restrictScalars R = Submodule.span R (monomialGenSet G) :=
  syzygySubmodule_restrictScalars_eq_span_monomialGenSet (hG.submodule_eq_span hμ).symm

end MonomialGenSet

/-! ### 2. Degree-bounded syzygies and leading-monomial linear independence -/

section DegreeBoundedSyzygy

variable {σ ι R : Type*} [CommRing R]

/-- The `R`-submodule of syzygies of `F` whose components all have total degree at most `d`. -/
noncomputable def syzygySubmoduleBound (F : ι → MvPolynomial σ R) (d : ℕ) :
    Submodule R (ι →₀ MvPolynomial σ R) where
  carrier := {s ∈ syzygySubmodule F | ∀ i, (s i).totalDegree ≤ d}
  zero_mem' := ⟨zero_mem _, fun _ ↦ by simp⟩
  add_mem' := fun ⟨hs, hsd⟩ ⟨ht, htd⟩ ↦
    ⟨add_mem hs ht, fun i ↦ (totalDegree_add _ _).trans (max_le (hsd i) (htd i))⟩
  smul_mem' := fun r s ⟨hs, hsd⟩ ↦
    ⟨((syzygySubmodule F).restrictScalars R).smul_mem r hs,
      fun i ↦ (totalDegree_smul_le r (s i)).trans (hsd i)⟩

/-- Definitional unfolding of `MvPolynomial.syzygySubmoduleBound`. -/
lemma syzygySubmoduleBound_def (F : ι → MvPolynomial σ R) (d : ℕ) :
    (syzygySubmoduleBound F d : Set (ι →₀ MvPolynomial σ R)) =
      {s ∈ syzygySubmodule F | ∀ i, (s i).totalDegree ≤ d} := rfl

/-- Membership characterization for `MvPolynomial.syzygySubmoduleBound`. -/
@[simp, grind =]
theorem mem_syzygySubmoduleBound_iff {F : ι → MvPolynomial σ R} {d : ℕ}
    {s : ι →₀ MvPolynomial σ R} :
    s ∈ syzygySubmoduleBound F d ↔ s ∈ syzygySubmodule F ∧ ∀ i, (s i).totalDegree ≤ d := Iff.rfl

/-- `syzygySubmoduleBound F d` is monotone in the degree bound `d`. -/
theorem syzygySubmoduleBound_mono (F : ι → MvPolynomial σ R) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    syzygySubmoduleBound F d₁ ≤ syzygySubmoduleBound F d₂ :=
  fun _ ⟨hs, hsd⟩ ↦ ⟨hs, fun i ↦ (hsd i).trans hd⟩

/-- Over a Noetherian ring (in particular any field `K`) and finitely many variables and generators,
`syzygySubmoduleBound F d` is finitely generated as an `R`-module. -/
instance instModuleFiniteSyzygySubmoduleBound [IsNoetherianRing R] [Finite σ] [Finite ι]
    (F : ι → MvPolynomial σ R) (d : ℕ) :
    Module.Finite R (syzygySubmoduleBound F d) := by
  have hfin_deg : Finite {s : σ →₀ ℕ // s.degree ≤ d} :=
    (Finsupp.finite_of_degree_le d).to_subtype
  have hfin_poly : Module.Finite R (restrictSupport R {s : σ →₀ ℕ | s.degree ≤ d}) :=
    Module.Finite.of_basis (basisRestrictSupport R {s : σ →₀ ℕ | s.degree ≤ d})
  have hfin_pi : Module.Finite R (ι → restrictSupport R {s : σ →₀ ℕ | s.degree ≤ d}) :=
    inferInstance
  let emb : syzygySubmoduleBound F d →ₗ[R] (ι → restrictSupport R {s : σ →₀ ℕ | s.degree ≤ d}) :=
    { toFun := fun s i ↦ ⟨s.1 i, (mem_restrictSupport_iff R).2 fun α hα ↦
        (le_totalDegree hα).trans (s.2.2 i)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hemb_inj : Function.Injective emb := fun s t hst ↦
    Subtype.ext (Finsupp.ext fun i ↦ congrArg Subtype.val (congrFun hst i))
  exact Module.Finite.equiv (LinearEquiv.ofInjective emb hemb_inj).symm

end DegreeBoundedSyzygy
end MvPolynomial

namespace MonomialOrder
open MvPolynomial

/-- For a degree-compatible monomial order `m` and a nonzero vector `p`, every component of `p`
has total degree at most `d` if and only if the `topEquiv m ι`-leading exponent of `p` has total
degree at most `d`. -/
theorem totalDegree_le_iff_degree_moduleDegree_topEquiv_le {σ ι R : Type*} [CommSemiring R]
    [LinearOrder ι] {m : MonomialOrder σ} (hm : m.IsDegreeCompatible)
    {p : ι →₀ MvPolynomial σ R} (hp : p ≠ 0) (d : ℕ) :
    (∀ i, (p i).totalDegree ≤ d) ↔ (moduleDegree (topEquiv m ι) hp).1.degree ≤ d := by
  classical
  refine ⟨fun hpd ↦ ?_, fun hdeg i ↦ Finset.sup_le fun β hβ ↦ ?_⟩
  · have hmem := moduleDegree_mem_moduleSupport (μ := topEquiv m ι) hp
    rw [mem_moduleSupport_iff, moduleCoeff_def] at hmem
    exact (le_totalDegree (mem_support_iff.2 hmem)).trans (hpd _)
  · have hmem : (β, i) ∈ moduleSupport p := by
      rw [mem_moduleSupport_iff, moduleCoeff_def]; exact mem_support_iff.1 hβ
    have hle := topEquiv_le_iff.1 (le_apply_moduleDegree (μ := topEquiv m ι) hp hmem)
    have hmle : β ≼[m] (moduleDegree (topEquiv m ι) hp).1 :=
      hle.elim (·.le) fun ⟨heq, _⟩ ↦ by dsimp only at heq; rw [heq]
    exact (hm.degree_le_of_le hmle).trans hdeg

end MonomialOrder

namespace MvPolynomial
open Finsupp Submodule MonomialOrder

section DegreeBoundedSyzygy

variable {σ ι R : Type*} [CommRing R]

private lemma submodule_bound_eq_span_deg [LinearOrder ι] [WellFoundedGT ι]
    {m : MonomialOrder σ} (hm : m.IsDegreeCompatible)
    {M : Submodule (MvPolynomial σ R) (ι →₀ MvPolynomial σ R)} {G : Set (ι →₀ MvPolynomial σ R)}
    (hG : IsModuleGroebnerBasis (topEquiv m ι) G M) (d : ℕ) (f : ι →₀ MvPolynomial σ R) :
    (f ∈ M ∧ ∀ i, (f i).totalDegree ≤ d) ↔
      f ∈ Submodule.span R {v ∈ monomialGenSet G | ∀ i, (v i).totalDegree ≤ d} := by
  classical
  let μ := topEquiv m ι
  have hμ : IsModuleMonomialOrder μ := isModuleMonomialOrder_topEquiv m ι
  refine ⟨fun ⟨hfM, hfd⟩ ↦ ?_, fun hf ↦ ?_⟩
  · rcases eq_or_ne f 0 with rfl | hf0
    · exact zero_mem _
    obtain ⟨g, hfg, hdeg⟩ := ((hG.isModuleRemainder_zero_iff_mem hμ).2 hfM).1
    rw [add_zero, Finsupp.linearCombination_apply, Finsupp.sum] at hfg; rw [hfg]
    refine Submodule.sum_mem _ fun b _ ↦ ?_
    rcases eq_or_ne (b : ι →₀ MvPolynomial σ R) 0 with hb0 | hb0
    · simp [hb0]
    have hgb : g b = ∑ γ ∈ (g b).support, (g b).coeff γ • monomial γ (1 : R) := by
      conv_lhs => rw [(g b).as_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_eq_C_mul, C_mul_monomial, mul_one]
    rw [hgb, Finset.sum_smul]
    refine Submodule.sum_mem _ fun γ hγ ↦ ?_
    rw [smul_assoc]
    refine Submodule.smul_mem _ ((g b).coeff γ) (Submodule.subset_span ⟨⟨b.1, b.2, γ, rfl⟩, ?_⟩)
    have hmg_ne : monomial γ (1 : R) • b.1 ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun v : ι →₀ MvPolynomial σ R ↦
        moduleCoeff v ((moduleDegree μ hb0).1 + γ, (moduleDegree μ hb0).2)) h0
      rw [moduleCoeff_monomial_smul_add, one_mul, ← moduleLeadingCoeff_of_ne_zero hb0,
        moduleCoeff_zero] at hc
      exact (moduleLeadingCoeff_ne_zero_iff.2 hb0) hc
    have hmg_deg : moduleDegree μ hmg_ne =
        ((moduleDegree μ hb0).1 + γ, (moduleDegree μ hb0).2) := by
      rw [moduleDegree_eq_iff]
      refine ⟨?_, fun p hp ↦ WithBot.coe_le_coe.1 ((le_moduleWithBotDegree hp).trans
        (moduleWithBotDegree_monomial_smul_le hμ γ (1 : R) hb0))⟩
      rw [mem_moduleSupport_iff, moduleCoeff_monomial_smul_add, one_mul,
        ← moduleLeadingCoeff_of_ne_zero hb0]
      exact moduleLeadingCoeff_ne_zero_iff.2 hb0
    refine (totalDegree_le_iff_degree_moduleDegree_topEquiv_le hm hmg_ne d).2 ?_
    have hle := topEquiv_le_iff.1 (WithBot.coe_le_coe.1
      ((hdeg b γ hγ hb0).trans_eq (coe_apply_moduleDegree (μ := μ) hf0).symm))
    have hmle : ((moduleDegree μ hb0).1 + γ) ≼[m] (moduleDegree μ hf0).1 :=
      hle.elim (·.le) fun ⟨heq, _⟩ ↦ by dsimp only at heq; rw [heq]
    rw [hmg_deg]
    exact (hm.degree_le_of_le hmle).trans
      ((totalDegree_le_iff_degree_moduleDegree_topEquiv_le hm hf0 d).1 hfd)
  · induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨g, hgG, γ, rfl⟩, hxd⟩ := hx
      exact ⟨Submodule.smul_mem _ _ (hG.subset hgG), hxd⟩
    | zero => exact ⟨zero_mem _, fun _ ↦ by simp⟩
    | add _ _ _ _ hx hy =>
      exact ⟨add_mem hx.1 hy.1, fun i ↦ (totalDegree_add _ _).trans (max_le (hx.2 i) (hy.2 i))⟩
    | smul c _ _ hx =>
      exact ⟨(M.restrictScalars R).smul_mem c hx.1, fun i ↦
        (totalDegree_smul_le c _).trans (hx.2 i)⟩

/-- Under a degree-compatible monomial order `m` and well-founded `>` on `ι`, if `G` is a
`topEquiv m ι`-module Gröbner basis of `syzygySubmodule F`, then `syzygySubmoduleBound F d` is
spanned over `R` by `{v ∈ monomialGenSet G | ∀ i, (v i).totalDegree ≤ d}`. -/
theorem syzygySubmoduleBound_eq_span_deg [LinearOrder ι] [WellFoundedGT ι]
    {m : MonomialOrder σ} (hm : m.IsDegreeCompatible) {F : ι → MvPolynomial σ R}
    {G : Set (ι →₀ MvPolynomial σ R)}
    (hG : IsModuleGroebnerBasis (topEquiv m ι) G (syzygySubmodule F)) (d : ℕ) :
    syzygySubmoduleBound F d =
      Submodule.span R {v ∈ monomialGenSet G | ∀ i, (v i).totalDegree ≤ d} := by
  ext f; exact submodule_bound_eq_span_deg hm hG d f

/-- Specialization of `syzygySubmoduleBound_eq_span_deg` to `MonomialOrder.degLex`. -/
theorem syzygySubmoduleBound_eq_span_deg_degLex [LinearOrder σ] [WellFoundedGT σ]
    [LinearOrder ι] [WellFoundedGT ι] {F : ι → MvPolynomial σ R}
    {G : Set (ι →₀ MvPolynomial σ R)}
    (hG : IsModuleGroebnerBasis (topEquiv degLex ι) G (syzygySubmodule F)) (d : ℕ) :
    syzygySubmoduleBound F d =
      Submodule.span R {v ∈ monomialGenSet G | ∀ i, (v i).totalDegree ≤ d} :=
  syzygySubmoduleBound_eq_span_deg isDegreeCompatible_degLex hG d

/-- Counterexample showing `[WellFoundedGT ι]` cannot be omitted from
`syzygySubmoduleBound_eq_span_deg`: for `ι = ℕ`, `F = 0`, and
`G = {single k 1 - single (k + 1) 1 | k : ℕ}`, `G` is a `topEquiv degLex ℕ`-Gröbner basis of
`syzygySubmodule F = ⊤`, yet `single 0 1 ∈ syzygySubmoduleBound F 0` does not lie in
`Submodule.span ℚ {v ∈ monomialGenSet G | ∀ i, (v i).totalDegree ≤ 0}`. -/
theorem exists_not_syzygySubmoduleBound_eq_span_deg_nat :
    ∃ (F : ℕ → MvPolynomial (Fin 1) ℚ) (G : Set (ℕ →₀ MvPolynomial (Fin 1) ℚ)),
      IsModuleGroebnerBasis (topEquiv degLex ℕ) G (syzygySubmodule F) ∧
        syzygySubmoduleBound F 0 ≠
          Submodule.span ℚ {v ∈ monomialGenSet G | ∀ i, (v i).totalDegree ≤ 0} := by
  classical
  let μ := topEquiv (degLex : MonomialOrder (Fin 1)) ℕ
  let F : ℕ → MvPolynomial (Fin 1) ℚ := fun _ ↦ 0
  let gk : ℕ → (ℕ →₀ MvPolynomial (Fin 1) ℚ) := fun k ↦
    Finsupp.single k (1 : MvPolynomial (Fin 1) ℚ) - Finsupp.single (k + 1) 1
  let G : Set (ℕ →₀ MvPolynomial (Fin 1) ℚ) := Set.range gk
  have hgk_ne (k : ℕ) : gk k ≠ 0 := fun h ↦ by
    simpa [gk] using congrArg (fun v : ℕ →₀ MvPolynomial (Fin 1) ℚ ↦ v k) h
  have hgk_deg (k : ℕ) : moduleDegree μ (hgk_ne k) = (0, k) := by
    rw [moduleDegree_eq_iff]
    refine ⟨by rw [mem_moduleSupport_iff, moduleCoeff_def]; simp [gk], fun ⟨α, u⟩ hmem ↦ ?_⟩
    rw [mem_moduleSupport_iff, moduleCoeff_def] at hmem
    have hsupp : u = k ∨ u = k + 1 := by
      by_contra hne; push Not at hne
      simp [gk, Ne.symm hne.1, Ne.symm hne.2] at hmem
    have hα : α = 0 := by
      by_contra hα0
      rcases hsupp with rfl | rfl <;> simp [gk, coeff_one, Ne.symm hα0] at hmem
    subst hα
    rcases hsupp with rfl | rfl
    · exact le_rfl
    · exact topEquiv_le_iff.2 (Or.inr ⟨rfl, Nat.le_succ k⟩)
  have hgk_lt (k : ℕ) : moduleLeadingTerm μ (gk k) = Finsupp.single k 1 := by
    rw [moduleLeadingTerm_of_ne_zero (hgk_ne k), moduleLeadingCoeff_of_ne_zero (hgk_ne k),
      hgk_deg k, moduleCoeff_def, moduleMonomial_def]
    simp [gk]
  have hsyz_top : syzygySubmodule F = ⊤ := eq_top_iff.2 fun v _ ↦ by
    rw [mem_syzygySubmodule_iff, Finsupp.linearCombination_apply]; simp [F]
  have hGB : IsModuleGroebnerBasis μ G (syzygySubmodule F) := by
    rw [hsyz_top]
    refine isModuleGroebnerBasis_iff.2 ⟨fun _ _ ↦ trivial,
      le_antisymm (Submodule.span_le.2 fun _ ⟨v, _, hlt⟩ ↦ ?_)
        (Submodule.span_mono (Set.image_mono (Set.subset_univ _)))⟩
    rw [← hlt]
    have htop : ∀ w : ℕ →₀ MvPolynomial (Fin 1) ℚ,
        w ∈ Submodule.span (MvPolynomial (Fin 1) ℚ) (moduleLeadingTerm μ '' G) := fun w ↦ by
      rw [← Finsupp.sum_single w, Finsupp.sum]
      refine Submodule.sum_mem _ fun k _ ↦ ?_
      have hsm : w k • Finsupp.single k (1 : MvPolynomial (Fin 1) ℚ) ∈
          Submodule.span (MvPolynomial (Fin 1) ℚ) (moduleLeadingTerm μ '' G) := by
        rw [← hgk_lt k]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨gk k, ⟨k, rfl⟩, rfl⟩)
      simpa [Finsupp.smul_single] using hsm
    exact htop _
  refine ⟨F, G, hGB, fun heq ↦ ?_⟩
  let e0 : ℕ →₀ MvPolynomial (Fin 1) ℚ := Finsupp.single 0 1
  have he0_mem : e0 ∈ syzygySubmoduleBound F 0 :=
    ⟨hsyz_top.symm ▸ trivial, fun i ↦ by by_cases hi : i = 0 <;> simp [e0, hi]⟩
  rw [heq] at he0_mem
  have hsum_zero : ∀ v ∈ Submodule.span ℚ {v ∈ monomialGenSet G | ∀ i, (v i).totalDegree ≤ 0},
      v.sum (fun _ p ↦ p) = 0 := fun v hv ↦ by
    induction hv using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨⟨_, ⟨k, rfl⟩, α, rfl⟩, -⟩ := hw
      have hsm : (monomial α (1 : ℚ) • gk k).sum (fun _ p ↦ p) =
          monomial α (1 : ℚ) * (gk k).sum (fun _ p ↦ p) := by
        rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum,
          Finset.sum_subset Finsupp.support_smul fun i _ hi ↦ by
            simpa using Finsupp.notMem_support_iff.1 hi]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [smul_eq_mul]
      have hgk_sum : (gk k).sum (fun _ p ↦ p) = 0 := by
        simp [gk, Finsupp.sum_sub_index, Finsupp.sum_single_index]
      rw [hsm, hgk_sum, mul_zero]
    | zero => simp
    | add x y _ _ hx hy =>
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hx, hy, add_zero]
    | smul c x _ hx =>
      have hc : (c • x).sum (fun _ p ↦ p) = c • x.sum (fun _ p ↦ p) := by
        rw [Finsupp.sum, Finsupp.sum, Finset.smul_sum,
          Finset.sum_subset Finsupp.support_smul fun i _ hi ↦ by
            simpa using Finsupp.notMem_support_iff.1 hi]
        exact Finset.sum_congr rfl fun _ _ ↦ rfl
      rw [hc, hx, smul_zero]
  have h1 := hsum_zero e0 he0_mem
  simp [e0] at h1

end DegreeBoundedSyzygy

end MvPolynomial

namespace MonomialOrder

open MvPolynomial Finsupp

/-- Any family of nonzero vectors `v : κ → ι →₀ MvPolynomial σ R` over a ring without zero
divisors whose `μ`-leading module monomials are pairwise distinct is `R`-linearly independent. -/
theorem linearIndependent_of_pairwise_ne_moduleDegree {σ ι κ R Λ : Type*} [CommRing R]
    [NoZeroDivisors R] [LinearOrder Λ] (μ : ((σ →₀ ℕ) × ι) ≃ Λ)
    {v : κ → ι →₀ MvPolynomial σ R} (hv : ∀ k, v k ≠ 0)
    (hinj : Pairwise fun j k ↦ moduleDegree μ (hv j) ≠ moduleDegree μ (hv k)) :
    LinearIndependent R v := by
  classical
  rw [linearIndependent_iff']; intro s c hsum k hk
  by_contra hck
  let s' := s.filter fun j ↦ c j ≠ 0
  obtain ⟨k₀, hk₀, hmax⟩ := s'.exists_mem_eq_sup' ⟨k, Finset.mem_filter.2 ⟨hk, hck⟩⟩
    fun j ↦ μ (moduleDegree μ (hv j))
  have hc0 := congrArg (fun f : ι →₀ MvPolynomial σ R ↦ moduleCoeff f (moduleDegree μ (hv k₀))) hsum
  rw [moduleCoeff_sum, moduleCoeff_zero] at hc0
  have hsingle : ∑ j ∈ s, moduleCoeff (c j • v j) (moduleDegree μ (hv k₀)) =
      c k₀ * moduleLeadingCoeff μ (v k₀) := by
    rw [Finset.sum_eq_single k₀]
    · rw [moduleCoeff_smul_ring, ← moduleLeadingCoeff_of_ne_zero (hv k₀)]
    · intro j hj hne
      by_cases hcj : c j = 0
      · simp [hcj]
      · have hlt : moduleWithBotDegree μ (v j) < (μ (moduleDegree μ (hv k₀)) : WithBot Λ) := by
          rw [← coe_apply_moduleDegree (hv j), WithBot.coe_lt_coe]
          refine lt_of_le_of_ne (hmax ▸ Finset.le_sup' (fun i ↦ μ (moduleDegree μ (hv i)))
            (Finset.mem_filter.2 ⟨hj, hcj⟩)) fun heq ↦ hinj hne (μ.injective heq)
        rw [moduleCoeff_smul_ring, moduleCoeff_eq_zero_of_lt hlt, mul_zero]
    · exact fun hnot ↦ absurd (Finset.mem_filter.1 hk₀).1 hnot
  rw [hsingle, mul_eq_zero] at hc0
  exact hc0.elim (Finset.mem_filter.1 hk₀).2 (moduleLeadingCoeff_ne_zero_iff.2 (hv k₀))

end MonomialOrder

/-! ### 3. Ideal generator change and syzygy conversion (Cox–Little–O'Shea Ch. 5.3 Lemma 3.7) -/

namespace MvPolynomial

open Finsupp Submodule

section GeneratorChange

/-- Left matrix multiplication on finitely supported module vectors
`(n →₀ MvPolynomial σ R) →ₗ[MvPolynomial σ R] (m →₀ MvPolynomial σ R)` via
`Finsupp.equivFunOnFinite`. -/
noncomputable def mulVecFinsupp {σ R m n : Type*} [CommSemiring R] [Fintype n] [Finite m]
    (A : Matrix m n (MvPolynomial σ R)) :
    (n →₀ MvPolynomial σ R) →ₗ[MvPolynomial σ R] (m →₀ MvPolynomial σ R) where
  toFun v := Finsupp.equivFunOnFinite.symm (Matrix.mulVec A (Finsupp.equivFunOnFinite v))
  map_add' u v := Finsupp.ext fun i ↦ by
    simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
  map_smul' c v := Finsupp.ext fun i ↦ by
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]

/-- Definitional unfolding of `MvPolynomial.mulVecFinsupp`. -/
lemma mulVecFinsupp_def {σ R m n : Type*} [CommSemiring R] [Fintype n] [Finite m]
    (A : Matrix m n (MvPolynomial σ R)) (v : n →₀ MvPolynomial σ R) :
    mulVecFinsupp A v =
      Finsupp.equivFunOnFinite.symm (Matrix.mulVec A (Finsupp.equivFunOnFinite v)) := rfl

/-- Coordinate evaluation of `MvPolynomial.mulVecFinsupp`. -/
@[simp, grind =]
theorem mulVecFinsupp_apply {σ R m n : Type*} [CommSemiring R] [Fintype n] [Finite m]
    (A : Matrix m n (MvPolynomial σ R)) (v : n →₀ MvPolynomial σ R) (i : m) :
    mulVecFinsupp A v i = ∑ j, A i j * v j := by simp [mulVecFinsupp_def, Matrix.mulVec, dotProduct]

/-- `mulVecFinsupp A` maps the `j`-th standard basis vector to the `j`-th column of `A`. -/
@[simp]
theorem mulVecFinsupp_single {σ R m n : Type*} [CommSemiring R] [Fintype n] [Finite m]
    (A : Matrix m n (MvPolynomial σ R)) (j : n) :
    mulVecFinsupp A (Finsupp.single j 1) = Finsupp.equivFunOnFinite.symm (A.col j) := by
  classical
  exact Finsupp.ext fun i ↦ by simp [Matrix.col_apply, Finsupp.single_apply]

/-- `mulVecFinsupp 1` is the identity linear map. -/
@[simp]
theorem mulVecFinsupp_one {σ R n : Type*} [CommSemiring R] [DecidableEq n] [Fintype n] :
    mulVecFinsupp (1 : Matrix n n (MvPolynomial σ R)) = LinearMap.id :=
  LinearMap.ext fun _ ↦ Finsupp.ext fun _ ↦ by simp [Matrix.one_apply]

/-- Compatibility of `mulVecFinsupp` with matrix multiplication. -/
theorem mulVecFinsupp_mul {σ R m n p : Type*} [CommSemiring R] [Fintype n] [Fintype p]
    [Finite m] (B : Matrix m p (MvPolynomial σ R)) (A : Matrix p n (MvPolynomial σ R)) :
    mulVecFinsupp (B * A) = (mulVecFinsupp B).comp (mulVecFinsupp A) := by
  refine LinearMap.ext fun v ↦ Finsupp.ext fun i ↦ ?_
  simp only [mulVecFinsupp_apply, LinearMap.comp_apply, Matrix.mul_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

/-- Linearity of `mulVecFinsupp` with respect to matrix subtraction. -/
theorem mulVecFinsupp_sub {σ R m n : Type*} [CommRing R] [Fintype n] [Finite m]
    (A B : Matrix m n (MvPolynomial σ R)) :
    mulVecFinsupp (A - B) = mulVecFinsupp A - mulVecFinsupp B :=
  LinearMap.ext fun _ ↦ Finsupp.ext fun _ ↦ by simp [sub_mul, Finset.sum_sub_distrib]

/-- If `F j = ∑ i, G i * A i j` for all `j`, then `mulVecFinsupp A` preserves
`Finsupp.linearCombination _`. -/
theorem linearCombination_mulVecFinsupp {σ R : Type*} {m n : ℕ} [CommRing R]
    (F : Fin n → MvPolynomial σ R) (G : Fin m → MvPolynomial σ R)
    (A : Matrix (Fin m) (Fin n) (MvPolynomial σ R)) (hF : ∀ j, F j = ∑ i, G i * A i j)
    (s : Fin n →₀ MvPolynomial σ R) :
    Finsupp.linearCombination (MvPolynomial σ R) G (mulVecFinsupp A s) =
      Finsupp.linearCombination (MvPolynomial σ R) F s := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  simp only [smul_eq_mul, mulVecFinsupp_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [hF j, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Conversion of syzygies under a generator-change matrix `A` satisfying `F = G * A`. -/
theorem mulVecFinsupp_mem_syzygySubmodule {σ R : Type*} {m n : ℕ} [CommRing R]
    {F : Fin n → MvPolynomial σ R} {G : Fin m → MvPolynomial σ R}
    {A : Matrix (Fin m) (Fin n) (MvPolynomial σ R)} (hF : ∀ j, F j = ∑ i, G i * A i j)
    {s : Fin n →₀ MvPolynomial σ R} (hs : s ∈ syzygySubmodule F) :
    mulVecFinsupp A s ∈ syzygySubmodule G := by
  rw [mem_syzygySubmodule_iff, linearCombination_mulVecFinsupp F G A hF]; exact hs

/-- **Cox–Little–O'Shea Ch. 5.3 Lemma 3.7 (syzygy conversion under ideal generator change)**:
given `F j = ∑ i, G i * A i j` and `G i = ∑ j, F j * B j i`, the syzygy module of `F` is spanned
by the image of `syzygySubmodule G` under `mulVecFinsupp B` together with the columns of
`1 - B * A`. -/
theorem syzygySubmodule_eq_map_sup_span_one_sub_mul {σ R : Type*} {n m : ℕ} [CommRing R]
    (F : Fin n → MvPolynomial σ R) (G : Fin m → MvPolynomial σ R)
    (A : Matrix (Fin m) (Fin n) (MvPolynomial σ R))
    (B : Matrix (Fin n) (Fin m) (MvPolynomial σ R))
    (hF : ∀ j, F j = ∑ i, G i * A i j) (hG : ∀ i, G i = ∑ j, F j * B j i) :
    syzygySubmodule F =
      Submodule.map (mulVecFinsupp B) (syzygySubmodule G) ⊔
        Submodule.span (MvPolynomial σ R)
          (Set.range fun j : Fin n ↦ Finsupp.equivFunOnFinite.symm ((1 - B * A).col j)) := by
  have hcol (j : Fin n) :
      Finsupp.equivFunOnFinite.symm ((1 - B * A).col j) ∈ syzygySubmodule F := by
    rw [← mulVecFinsupp_single, mem_syzygySubmodule_iff, mulVecFinsupp_sub, mulVecFinsupp_one,
      mulVecFinsupp_mul, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub,
      linearCombination_mulVecFinsupp G F B hG, linearCombination_mulVecFinsupp F G A hF, sub_self]
  refine le_antisymm (fun s hs ↦ ?_) (sup_le ?_ (Submodule.span_le.2 ?_))
  · have hdecomp : s = mulVecFinsupp B (mulVecFinsupp A s) + mulVecFinsupp (1 - B * A) s := by
      rw [mulVecFinsupp_sub, mulVecFinsupp_one, mulVecFinsupp_mul, LinearMap.sub_apply,
        LinearMap.id_apply, LinearMap.comp_apply, add_sub_cancel]
    rw [hdecomp]
    refine Submodule.add_mem_sup
      (Submodule.mem_map_of_mem (mulVecFinsupp_mem_syzygySubmodule hF hs)) ?_
    have hexp : mulVecFinsupp (1 - B * A) s = ∑ j : Fin n,
        s j • Finsupp.equivFunOnFinite.symm ((1 - B * A).col j) := by
      conv_lhs =>
        rw [← Finsupp.sum_single s, Finsupp.sum_fintype _ _ (fun _ ↦ Finsupp.single_zero _),
          map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mulVecFinsupp_single, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hexp]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rintro _ ⟨_, ht, rfl⟩; exact mulVecFinsupp_mem_syzygySubmodule hG ht
  · rintro _ ⟨j, rfl⟩; exact hcol j

/-- **Separation witness for missing kernel vs `1 - B * A`**: over `ℚ[x₀]` with `n = m = 3`,
`F = G = ![X 0, X 0, X 0]`, `A = 1`, and `B` supported in row `0`, the image of
`syzygySubmodule G` under `B` together with `syzygySubmodule F ⊓ ker A` is strictly smaller than
`syzygySubmodule F`. -/
theorem exists_syzygySubmodule_map_sup_inf_ker_lt :
    let F : Fin 3 → MvPolynomial (Fin 1) ℚ := ![X 0, X 0, X 0]
    let G : Fin 3 → MvPolynomial (Fin 1) ℚ := ![X 0, X 0, X 0]
    let A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 1) ℚ) := 1
    let B : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 1) ℚ) :=
      Matrix.of (fun i _ ↦ if i = 0 then 1 else 0)
    (∀ j, F j = ∑ i, G i * A i j) ∧ (∀ i, G i = ∑ j, F j * B j i) ∧
      Submodule.map (mulVecFinsupp B) (syzygySubmodule G) ⊔
          (syzygySubmodule F ⊓ LinearMap.ker (mulVecFinsupp A)) <
        syzygySubmodule F := by
  intro F G A B
  refine ⟨fun j ↦ by fin_cases j <;> simp [F, G, A, Matrix.one_apply],
    fun i ↦ by fin_cases i <;> simp [F, G, B], ?_⟩
  have hmap_bot : Submodule.map (mulVecFinsupp B) (syzygySubmodule G) = ⊥ := by
    rw [eq_bot_iff]; rintro _ ⟨t, ht, rfl⟩
    rw [SetLike.mem_coe, mem_syzygySubmodule_iff_fintype_sum, Fin.sum_univ_three] at ht
    have ht0 : t 0 + t 1 + t 2 = 0 :=
      (mul_eq_zero.1 (by simpa [G, add_mul, add_assoc] using ht)).resolve_right (X_ne_zero 0)
    exact Finsupp.ext fun i ↦ by fin_cases i <;> simp [B, Fin.sum_univ_three, ht0]
  rw [hmap_bot, show LinearMap.ker (mulVecFinsupp A) = ⊥ by simp [A], inf_bot_eq, bot_sup_eq,
    bot_lt_iff_ne_bot]
  intro hbot
  let s0 : Fin 3 →₀ MvPolynomial (Fin 1) ℚ := Finsupp.single 1 1 - Finsupp.single 2 1
  have hs0_mem : s0 ∈ syzygySubmodule F := by
    rw [mem_syzygySubmodule_iff_fintype_sum, Fin.sum_univ_three]; simp [s0, F]
  rw [hbot, Submodule.mem_bot] at hs0_mem
  simpa [s0] using congrArg (fun v : Fin 3 →₀ MvPolynomial (Fin 1) ℚ ↦ v 1) hs0_mem

end GeneratorChange

/-! ### 4. Comprehensive Gröbner systems, specialization, and parameter-free elimination -/

section ComprehensiveGroebner

variable {τ σ R : Type*}

/-- Parameter specialization `MvPolynomial (τ ⊕ σ) R →ₐ[R] MvPolynomial σ R`, evaluating parameter
variables `τ` at `α : τ → R` while fixing state variables `σ`. -/
noncomputable def specializeParam [CommSemiring R] (α : τ → R) :
    MvPolynomial (τ ⊕ σ) R →ₐ[R] MvPolynomial σ R := aeval (Sum.elim (C ∘ α) X)

/-- Definitional unfolding of `MvPolynomial.specializeParam`. -/
lemma specializeParam_def [CommSemiring R] (α : τ → R) :
    specializeParam (σ := σ) α = aeval (Sum.elim (C ∘ α) X) := rfl

/-- Parameter specialization evaluates `X (Sum.inl t)` to `C (α t)`. -/
@[simp, grind =]
theorem specializeParam_X_inl [CommSemiring R] (α : τ → R) (t : τ) :
    specializeParam (σ := σ) α (X (Sum.inl t)) = C (α t) := by simp [specializeParam_def]

/-- Parameter specialization fixes state variables `X (Sum.inr s)`. -/
@[simp, grind =]
theorem specializeParam_X_inr [CommSemiring R] (α : τ → R) (s : σ) :
    specializeParam (σ := σ) α (X (Sum.inr s)) = X s := by simp [specializeParam_def]

/-- Parameter specialization fixes polynomials involving only state variables `σ`. -/
@[simp, grind =]
theorem specializeParam_rename_inr [CommSemiring R] (α : τ → R) (p : MvPolynomial σ R) :
    specializeParam α (rename Sum.inr p) = p :=
  AlgHom.congr_fun (by ext s; simp :
    (specializeParam (τ := τ) (σ := σ) α).comp (rename (R := R) Sum.inr) =
      AlgHom.id R (MvPolynomial σ R)) p

/-- Every Zariski-constructible branch `{α | (∀ p ∈ E, eval α p = 0) ∧ (∀ q ∈ N, eval α q ≠ 0)}`
defined by finite polynomial sets `E` and `N` over a linearly ordered ring is semialgebraic. -/
theorem isSemialgebraic_constructibleBranch [CommRing R] [LinearOrder R]
    {E N : Set (MvPolynomial τ R)} (hE : E.Finite) (hN : N.Finite) :
    TauCeti.IsSemialgebraic
      {α : τ → R | (∀ p ∈ E, eval α p = 0) ∧ (∀ q ∈ N, eval α q ≠ 0)} := by
  have hset : {α : τ → R | (∀ p ∈ E, eval α p = 0) ∧ (∀ q ∈ N, eval α q ≠ 0)} =
      (⋂ p ∈ E, {α : τ → R | eval α p = 0}) ∩ (⋂ q ∈ N, {α : τ → R | eval α q ≠ 0}) := by
    ext α; simp
  rw [hset]
  exact (TauCeti.IsSemialgebraic.biInter hE fun p _ ↦
    TauCeti.isSemialgebraic_eval_eq_zero p).inter
    (TauCeti.IsSemialgebraic.biInter hN fun q _ ↦ TauCeti.isSemialgebraic_eval_ne_zero q)

end ComprehensiveGroebner

end MvPolynomial

namespace MonomialOrder

open MvPolynomial

section CGS

variable {σ τ R : Type*} {n l : ℕ}

/-- A finite family `(A_i, G_i)` is a **comprehensive Gröbner system** on `S ⊆ τ → R` for `F`
under `m : MonomialOrder σ` if `S ⊆ ⋃ i, A_i` and for every `i` and every `α ∈ A_i`, the
specialized set `specializeParam α '' G_i` is an `m`-Gröbner basis of the specialized ideal
`⟨specializeParam α (F j)⟩`. -/
def IsComprehensiveGroebnerSystem (m : MonomialOrder σ) [CommRing R]
    (F : Fin n → MvPolynomial (τ ⊕ σ) R) (S : Set (τ → R))
    (branches : Fin l → Set (τ → R) × Set (MvPolynomial (τ ⊕ σ) R)) : Prop :=
  S ⊆ ⋃ i, (branches i).1 ∧
    ∀ i, ∀ α ∈ (branches i).1,
      m.IsGroebnerBasis (specializeParam α '' (branches i).2)
        (Ideal.span (Set.range fun j ↦ specializeParam α (F j)))

variable {m : MonomialOrder σ} [CommRing R] {F : Fin n → MvPolynomial (τ ⊕ σ) R}
  {S : Set (τ → R)} {branches : Fin l → Set (τ → R) × Set (MvPolynomial (τ ⊕ σ) R)}

/-- Definitional unfolding of `MonomialOrder.IsComprehensiveGroebnerSystem`. -/
lemma isComprehensiveGroebnerSystem_def (m : MonomialOrder σ) (F : Fin n → MvPolynomial (τ ⊕ σ) R)
    (S : Set (τ → R)) (branches : Fin l → Set (τ → R) × Set (MvPolynomial (τ ⊕ σ) R)) :
    m.IsComprehensiveGroebnerSystem F S branches =
      (S ⊆ ⋃ i, (branches i).1 ∧ ∀ i, ∀ α ∈ (branches i).1,
        m.IsGroebnerBasis (specializeParam α '' (branches i).2)
          (Ideal.span (Set.range fun j ↦ specializeParam α (F j)))) := rfl

/-- Characterization of `MonomialOrder.IsComprehensiveGroebnerSystem`. -/
@[grind =]
theorem isComprehensiveGroebnerSystem_iff (m : MonomialOrder σ)
    (F : Fin n → MvPolynomial (τ ⊕ σ) R) (S : Set (τ → R))
    (branches : Fin l → Set (τ → R) × Set (MvPolynomial (τ ⊕ σ) R)) :
    m.IsComprehensiveGroebnerSystem F S branches ↔
      S ⊆ ⋃ i, (branches i).1 ∧ ∀ i, ∀ α ∈ (branches i).1,
        m.IsGroebnerBasis (specializeParam α '' (branches i).2)
          (Ideal.span (Set.range fun j ↦ specializeParam α (F j))) := Iff.rfl

/-- Parameter-space coverage of a comprehensive Gröbner system. -/
lemma IsComprehensiveGroebnerSystem.cover (h : m.IsComprehensiveGroebnerSystem F S branches) :
    S ⊆ ⋃ i, (branches i).1 := h.1

/-- Specialized Gröbner basis property on each branch of a comprehensive Gröbner system. -/
lemma IsComprehensiveGroebnerSystem.isGroebnerBasis
    (h : m.IsComprehensiveGroebnerSystem F S branches) {i : Fin l} {α : τ → R}
    (hα : α ∈ (branches i).1) :
    m.IsGroebnerBasis (specializeParam α '' (branches i).2)
      (Ideal.span (Set.range fun j ↦ specializeParam α (F j))) := h.2 i α hα

/-- On every branch of a comprehensive Gröbner system, the specialized branch basis generates
the same ideal as the specialized original system `F`. -/
theorem IsComprehensiveGroebnerSystem.span_specializeParam_eq
    (h : m.IsComprehensiveGroebnerSystem F S branches) {i : Fin l} {α : τ → R}
    (hα : α ∈ (branches i).1) :
    Ideal.span (Set.range fun j ↦ specializeParam α (F j)) =
      Ideal.span (specializeParam α '' (branches i).2) :=
  (h.isGroebnerBasis hα).ideal_eq_span

/-- **Branchwise syzygy conversion for a comprehensive Gröbner system**: for a finite branch
basis `Gi` with `(branches i).2 = Set.range Gi` and any `α ∈ (branches i).1`, there exist
specialized conversion matrices `A, B` over `MvPolynomial σ R` converting between
`syzygySubmodule (specializeParam α ∘ Gi)` and `syzygySubmodule (specializeParam α ∘ F)`. -/
theorem IsComprehensiveGroebnerSystem.syzygy_conversion_on_branch
    (h : m.IsComprehensiveGroebnerSystem F S branches) {i : Fin l} {mi : ℕ}
    (Gi : Fin mi → MvPolynomial (τ ⊕ σ) R) (hGi : (branches i).2 = Set.range Gi)
    {α : τ → R} (hα : α ∈ (branches i).1) :
    ∃ (A : Matrix (Fin mi) (Fin n) (MvPolynomial σ R))
      (B : Matrix (Fin n) (Fin mi) (MvPolynomial σ R)),
      (∀ j, specializeParam α (F j) = ∑ k, specializeParam α (Gi k) * A k j) ∧
      (∀ k, specializeParam α (Gi k) = ∑ j, specializeParam α (F j) * B j k) ∧
      syzygySubmodule (specializeParam α ∘ F) =
        Submodule.map (mulVecFinsupp B) (syzygySubmodule (specializeParam α ∘ Gi)) ⊔
          Submodule.span (MvPolynomial σ R)
            (Set.range fun j : Fin n ↦ Finsupp.equivFunOnFinite.symm ((1 - B * A).col j)) := by
  classical
  have hspan : Ideal.span (Set.range (specializeParam α ∘ F)) =
      Ideal.span (Set.range (specializeParam α ∘ Gi)) := by
    simpa only [Function.comp_def, hGi, ← Set.range_comp] using h.span_specializeParam_eq hα
  choose a ha using fun j ↦
    (Submodule.mem_span_range_iff_exists_fun (MvPolynomial σ R)).1
      (hspan ▸ Ideal.subset_span (Set.mem_range_self j))
  choose b hb using fun k ↦
    (Submodule.mem_span_range_iff_exists_fun (MvPolynomial σ R)).1
      (hspan.symm ▸ Ideal.subset_span (Set.mem_range_self k))
  let A : Matrix (Fin mi) (Fin n) (MvPolynomial σ R) := Matrix.of fun k j ↦ a j k
  let B : Matrix (Fin n) (Fin mi) (MvPolynomial σ R) := Matrix.of fun j k ↦ b k j
  have hFA (j : Fin n) : specializeParam α (F j) = ∑ k, specializeParam α (Gi k) * A k j := by
    simpa [A, smul_eq_mul, mul_comm] using (ha j).symm
  have hGB (k : Fin mi) : specializeParam α (Gi k) = ∑ j, specializeParam α (F j) * B j k := by
    simpa [B, smul_eq_mul, mul_comm] using (hb k).symm
  exact ⟨A, B, hFA, hGB, syzygySubmodule_eq_map_sup_span_one_sub_mul (specializeParam α ∘ F)
    (specializeParam α ∘ Gi) A B hFA hGB⟩

/-- Concrete non-degenerate comprehensive Gröbner system over `ℚ` with semialgebraic branches
`{α | α 0 = 0}` and `{α | α 0 ≠ 0}` for `F = ![k * x₀ + x₁, x₁]`. -/
theorem exists_nontrivial_isComprehensiveGroebnerSystem_semialgebraic (m : MonomialOrder (Fin 2)) :
    ∃ (F : Fin 2 → MvPolynomial (Fin 1 ⊕ Fin 2) ℚ)
      (branches : Fin 2 → Set (Fin 1 → ℚ) × Set (MvPolynomial (Fin 1 ⊕ Fin 2) ℚ)),
      m.IsComprehensiveGroebnerSystem F Set.univ branches ∧
        ∀ i, TauCeti.IsSemialgebraic (branches i).1 := by
  classical
  let k : MvPolynomial (Fin 1 ⊕ Fin 2) ℚ := X (Sum.inl 0)
  let x0 : MvPolynomial (Fin 1 ⊕ Fin 2) ℚ := X (Sum.inr 0)
  let x1 : MvPolynomial (Fin 1 ⊕ Fin 2) ℚ := X (Sum.inr 1)
  let F : Fin 2 → MvPolynomial (Fin 1 ⊕ Fin 2) ℚ := ![k * x0 + x1, x1]
  let A0 : Set (Fin 1 → ℚ) := {α | α 0 = 0}; let A1 : Set (Fin 1 → ℚ) := {α | α 0 ≠ 0}
  let branches : Fin 2 → Set (Fin 1 → ℚ) × Set (MvPolynomial (Fin 1 ⊕ Fin 2) ℚ) :=
    ![(A0, {x1}), (A1, {k * x0, x1})]
  refine ⟨F, branches, ⟨fun α _ ↦ ?_, fun i α hα ↦ ?_⟩, fun i ↦ ?_⟩
  · exact if h0 : α 0 = 0 then Set.mem_iUnion.2 ⟨0, h0⟩ else Set.mem_iUnion.2 ⟨1, h0⟩
  · fin_cases i
    · dsimp at hα ⊢; have hα0 : α 0 = 0 := hα
      have himg : specializeParam α '' (branches 0).2 = {(X 1 : MvPolynomial (Fin 2) ℚ)} := by
        simp [branches, x1]
      have hsp : Ideal.span (Set.range fun j ↦ specializeParam α (F j)) =
          Ideal.span {(X 1 : MvPolynomial (Fin 2) ℚ)} := le_antisymm
        (Ideal.span_le.2 fun _ ⟨j, hj⟩ ↦ by subst hj; fin_cases j <;> simp [F, k, x0, x1, hα0])
        (Ideal.span_le.2 fun _ h ↦ by subst h; exact Ideal.subset_span ⟨1, by simp [F, x1]⟩)
      rw [himg, hsp]
      refine (m.isGroebnerBasis_iff_forall_exists_degree_le_degree fun g _ hg0 ↦
        m.isUnit_leadingCoeff.2 hg0).2 ⟨Ideal.subset_span, fun p hp hp0 ↦ ?_⟩
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 hp
      have hq0 : q ≠ 0 := fun h ↦ hp0 (by simp [h])
      exact ⟨X 1, rfl, X_ne_zero 1, by
        rw [m.degree_mul (X_ne_zero 1) hq0, m.degree_X]; exact le_self_add⟩
    · dsimp at hα ⊢
      have hα0 : α 0 ≠ 0 := hα
      have himg : specializeParam α '' (branches 1).2 =
          {(C (α 0) * X 0 : MvPolynomial (Fin 2) ℚ), X 1} := by
        ext p; simp [branches, k, x0, x1]
      have hsp : Ideal.span (Set.range fun j ↦ specializeParam α (F j)) =
          Ideal.span {(C (α 0) * X 0 : MvPolynomial (Fin 2) ℚ), X 1} := by
        refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
        · rintro _ ⟨j, rfl⟩; fin_cases j
          · change specializeParam α (k * x0 + x1) ∈ _
            simp only [map_add, map_mul, specializeParam_X_inl, specializeParam_X_inr, k, x0, x1]
            exact Ideal.add_mem _ (Ideal.subset_span (Set.mem_insert _ _))
              (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          · exact Ideal.subset_span (Set.mem_insert_of_mem _ (by simp [F, x1]))
        · rintro p (rfl | rfl)
          · have hsub : C (α 0) * X (0 : Fin 2) =
                specializeParam α (F 0) - specializeParam α (F 1) := by simp [F, k, x0, x1]
            rw [hsub]
            exact Ideal.sub_mem _ (Ideal.subset_span ⟨0, rfl⟩) (Ideal.subset_span ⟨1, rfl⟩)
          · exact Ideal.subset_span ⟨1, by simp [F, x1]⟩
      rw [himg, hsp]
      have hmon0 : (C (α 0) * X (0 : Fin 2)) = monomial (Finsupp.single 0 1) (α 0) := by
        simp [monomial_eq]
      have hdeg0 : m.degree (C (α 0) * X (0 : Fin 2)) = Finsupp.single 0 1 := by
        rw [hmon0, m.degree_monomial, ite_eq_right_iff.2 (fun h ↦ absurd h hα0)]
      refine (m.isGroebnerBasis_iff_forall_exists_degree_le_degree fun g _ hg0 ↦
        m.isUnit_leadingCoeff.2 hg0).2 ⟨Ideal.subset_span, fun p hp hp0 ↦ ?_⟩
      obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hp
      by_contra! hnot
      have hsupp_mem (q : MvPolynomial (Fin 2) ℚ) (j : Fin 2) (c : ℚ) :
          ∀ d ∈ (q * (C c * X j)).support, d j ≠ 0 := fun d hd ↦ by
        obtain ⟨u, _, v, hv, rfl⟩ := Finset.mem_add.1 (support_mul _ _ hd)
        have hvj : v = Finsupp.single j 1 :=
          Finset.mem_singleton.1 (support_monomial_subset (by simpa [monomial_eq] using hv))
        rw [hvj, Finsupp.add_apply, Finsupp.single_eq_same]; omega
      rcases Finset.mem_union.1 (support_add (m.degree_mem_support hp0)) with hd | hd
      · have h0 := hsupp_mem a 0 (α 0) _ hd
        refine hnot (C (α 0) * X 0) (Set.mem_insert _ _) (by rw [hmon0]; simp [hα0]) ?_
        rw [hdeg0]; intro i; simp only [Finsupp.single_apply]; split_ifs with hi
        · exact Nat.pos_of_ne_zero (hi ▸ h0)
        · exact Nat.zero_le _
      · have h1 := hsupp_mem b 1 1 _ (by simpa using hd)
        refine hnot (X 1) (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (X_ne_zero 1) ?_
        rw [m.degree_X]; intro i; simp only [Finsupp.single_apply]; split_ifs with hi
        · exact Nat.pos_of_ne_zero (hi ▸ h1)
        · exact Nat.zero_le _
  · fin_cases i
    · simpa [branches, A0] using MvPolynomial.isSemialgebraic_constructibleBranch (τ := Fin 1)
        (R := ℚ) (E := {X 0}) (N := ∅) (Set.finite_singleton _) Set.finite_empty
    · simpa [branches, A1] using MvPolynomial.isSemialgebraic_constructibleBranch (τ := Fin 1)
        (R := ℚ) (E := ∅) (N := {X 0}) Set.finite_empty (Set.finite_singleton _)

end CGS

end MonomialOrder

/-! ### 5. Block elimination for parameter-free syzygies -/

namespace MvPolynomial

open Finsupp

/-- A vector `s : ι →₀ MvPolynomial σ R` lifts along `rename Sum.inr` to a syzygy of
`F : ι → MvPolynomial (τ ⊕ σ) R` if and only if `s` is a syzygy of every `τ`-monomial
coefficient family `(sumAlgEquiv R τ σ (F i)).coeff β`. -/
theorem mem_syzygySubmodule_mapRange_rename_inr_iff {τ σ ι R : Type*} [CommRing R]
    (F : ι → MvPolynomial (τ ⊕ σ) R) (s : ι →₀ MvPolynomial σ R) :
    s.mapRange (rename (R := R) (Sum.inr : σ → τ ⊕ σ)) (map_zero _) ∈ syzygySubmodule F ↔
      ∀ β : τ →₀ ℕ, s ∈ syzygySubmodule (fun i ↦ (sumAlgEquiv R τ σ (F i)).coeff β) := by
  classical
  rw [mem_syzygySubmodule_iff, Finsupp.linearCombination_apply]
  have heq : sumAlgEquiv R τ σ
      ((s.mapRange (rename (R := R) (Sum.inr : σ → τ ⊕ σ)) (map_zero _)).sum
        fun i p ↦ p • F i) =
      ∑ i ∈ s.support, C (s i) * sumAlgEquiv R τ σ (F i) := by
    rw [Finsupp.sum_mapRange_index (h := fun i p ↦ p • F i) (fun _ ↦ zero_smul _ _),
      Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_eq_mul, map_mul]
    have hC : sumAlgEquiv R τ σ (rename (Sum.inr : σ → τ ⊕ σ) (s i)) = C (s i) := by
      have := AlgHom.congr_fun
        (sumAlgEquiv_comp_rename_inr (R := R) (S₁ := τ) (S₂ := σ)) (s i)
      simpa [IsScalarTower.toAlgHom_apply, algebraMap_eq] using this
    rw [hC]
  rw [← (sumAlgEquiv R τ σ).injective.eq_iff, map_zero, heq, MvPolynomial.ext_iff]
  refine forall_congr' fun β ↦ ?_
  rw [coeff_sum, AddMonoidAlgebra.coeff_zero, mem_syzygySubmodule_iff,
    Finsupp.linearCombination_apply, Finsupp.sum]
  simp [coeff_C_mul, smul_eq_mul]

/-- Over an infinite integral domain `R`, a parameter-free vector `s : ι →₀ MvPolynomial σ R`
lifts to `syzygySubmodule F` if and only if `s ∈ syzygySubmodule (specializeParam α ∘ F)` for
all parameter values `α : τ → R`. -/
theorem mem_syzygySubmodule_mapRange_rename_inr_iff_forall_specializeParam {τ σ ι R : Type*}
    [CommRing R] [IsDomain R] [Infinite R] (F : ι → MvPolynomial (τ ⊕ σ) R)
    (s : ι →₀ MvPolynomial σ R) :
    s.mapRange (rename (R := R) (Sum.inr : σ → τ ⊕ σ)) (map_zero _) ∈ syzygySubmodule F ↔
      ∀ α : τ → R, s ∈ syzygySubmodule (specializeParam α ∘ F) := by
  classical
  refine ⟨fun hs α ↦ ?_, fun hα ↦ (mem_syzygySubmodule_mapRange_rename_inr_iff F s).2 fun β ↦ ?_⟩
  · have h0 := congrArg (specializeParam α) ((mem_syzygySubmodule_iff).1 hs)
    rw [map_zero, Finsupp.linearCombination_apply,
      Finsupp.sum_mapRange_index (h := fun i p ↦ p • F i) (fun _ ↦ zero_smul _ _),
      Finsupp.sum, map_sum] at h0
    rw [mem_syzygySubmodule_iff, Finsupp.linearCombination_apply, Finsupp.sum, ← h0]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [smul_eq_mul]
  · let Q : MvPolynomial τ (MvPolynomial σ R) :=
      ∑ i ∈ s.support, C (s i) * sumAlgEquiv R τ σ (F i)
    have heval (α : τ → R) : eval (C ∘ α) Q =
        Finsupp.linearCombination (MvPolynomial σ R) (specializeParam α ∘ F) s := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      simp only [Q, map_sum, map_mul, eval_C, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
      have hsp : ((aeval (C ∘ α)).restrictScalars R).comp (sumAlgEquiv R τ σ).toAlgHom =
          specializeParam α := by ext x; rcases x with t | j <;> simp
      exact AlgHom.congr_fun hsp (F i)
    have hcoeff (γ : σ →₀ ℕ) : (Q.coeff β).coeff γ = 0 := by
      let P : MvPolynomial τ R := ∑ δ ∈ Q.support, monomial δ ((Q.coeff δ).coeff γ)
      have hP : ∀ α : τ → R, eval α P = 0 := fun α ↦ by
        have h0 : ((eval (C ∘ α)) Q).coeff γ = 0 := by
          rw [heval α, mem_syzygySubmodule_iff.1 (hα α)]; simp
        rw [← h0]; simp only [P, map_sum, eval_monomial]
        conv_rhs => rw [Q.as_sum, map_sum, coeff_sum]
        refine Finset.sum_congr rfl fun δ _ ↦ ?_
        rw [eval_monomial, Finsupp.prod, Finsupp.prod]
        simp only [Function.comp_apply, ← map_pow, ← map_prod]
        rw [mul_comm (Q.coeff δ), coeff_C_mul, mul_comm]
      have hP0 : P = 0 := MvPolynomial.funext hP
      have hδ := congrArg (fun p : MvPolynomial τ R ↦ p.coeff β) hP0
      by_cases hβ : β ∈ Q.support
      · simpa [P, coeff_monomial, hβ] using hδ
      · exact congrArg (fun p : MvPolynomial σ R ↦ p.coeff γ)
          (MvPolynomial.notMem_support_iff.1 hβ) ▸ rfl
    rw [mem_syzygySubmodule_iff, Finsupp.linearCombination_apply, Finsupp.sum]
    ext γ
    have hq : Q.coeff β = ∑ i ∈ s.support, s i * (sumAlgEquiv R τ σ (F i)).coeff β := by
      simp [Q, coeff_C_mul]
    simpa [smul_eq_mul, ← hq] using hcoeff γ

end MvPolynomial

namespace MonomialOrder

open MvPolynomial Finsupp

section SyzygyBlockElimination

private lemma mapRange_rename_inr_apply {τ σ ι R : Type*} [CommSemiring R]
    (s : ι →₀ MvPolynomial σ R) (u : ι) :
    s.mapRange (rename (R := R) (Sum.inr : σ → τ ⊕ σ)) (map_zero _) u = rename Sum.inr (s u) := rfl

private lemma topEquiv_sumLex_le_iff {τ σ ι : Type*} [LinearOrder ι]
    (m_τ : MonomialOrder τ) (m_σ : MonomialOrder σ) (a b : σ →₀ ℕ) (u v : ι) :
    topEquiv (m_τ.sumLex m_σ) ι (a.mapDomain Sum.inr, u) ≤
        topEquiv (m_τ.sumLex m_σ) ι (b.mapDomain Sum.inr, v) ↔
      topEquiv m_σ ι (a, u) ≤ topEquiv m_σ ι (b, v) := by
  rw [topEquiv_le_iff, topEquiv_le_iff, mapDomain_inr_sumLex_lt_iff,
    (Finsupp.mapDomain_injective Sum.inr_injective).eq_iff]

private lemma moduleLeadingTerm_topEquiv_mapRange_inr {τ σ ι R : Type*} [CommSemiring R]
    [LinearOrder ι] (m_τ : MonomialOrder τ) (m_σ : MonomialOrder σ)
    (s : ι →₀ MvPolynomial σ R) :
    moduleLeadingTerm (topEquiv (m_τ.sumLex m_σ) ι)
        (s.mapRange (rename (R := R) (Sum.inr : σ → τ ⊕ σ)) (map_zero _)) =
      (moduleLeadingTerm (topEquiv m_σ ι) s).mapRange (rename Sum.inr) (map_zero _) := by
  classical
  let μ := topEquiv (m_τ.sumLex m_σ) ι
  let μ_σ := topEquiv m_σ ι
  let s' : ι →₀ MvPolynomial (τ ⊕ σ) R := s.mapRange (rename (R := R) Sum.inr) (map_zero _)
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  have hs'0 : s' ≠ 0 := fun h ↦ hs0 (Finsupp.ext fun u ↦ rename_injective Sum.inr
    Sum.inr_injective (by simpa [s'] using congrArg (fun v : ι →₀ MvPolynomial (τ ⊕ σ) R ↦ v u) h))
  have hdeg : moduleDegree μ hs'0 =
      ((moduleDegree μ_σ hs0).1.mapDomain Sum.inr, (moduleDegree μ_σ hs0).2) := by
    rw [moduleDegree_eq_iff]
    refine ⟨?_, fun ⟨β, u⟩ hmem ↦ ?_⟩
    · rw [mem_moduleSupport_iff, moduleCoeff_def, mapRange_rename_inr_apply,
        coeff_rename_mapDomain _ Sum.inr_injective]
      exact mem_moduleSupport_iff.1 (moduleDegree_mem_moduleSupport hs0)
    · rw [mem_moduleSupport_iff, moduleCoeff_def, mapRange_rename_inr_apply] at hmem
      have hsupp : β ∈ (rename (R := R) (Sum.inr : σ → τ ⊕ σ) (s u)).support :=
        MvPolynomial.mem_support_iff.2 hmem
      rw [support_rename_of_injective Sum.inr_injective] at hsupp
      obtain ⟨α, hα, rfl⟩ := Finset.mem_image.1 hsupp
      exact (topEquiv_sumLex_le_iff m_τ m_σ _ _ _ _).2 (le_apply_moduleDegree hs0
        (mem_moduleSupport_iff.2 (MvPolynomial.mem_support_iff.1 hα)))
  rw [moduleLeadingTerm_of_ne_zero hs'0, moduleLeadingTerm_of_ne_zero hs0, hdeg,
    moduleLeadingCoeff_of_ne_zero hs'0, moduleLeadingCoeff_of_ne_zero hs0, hdeg,
    moduleCoeff_def, mapRange_rename_inr_apply, coeff_rename_mapDomain _ Sum.inr_injective,
    moduleMonomial_def, moduleMonomial_def]
  refine Finsupp.ext fun u ↦ ?_
  rw [mapRange_rename_inr_apply, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> simp [μ_σ, rename_monomial, moduleCoeff_def]

/-- **Block elimination for parameter-free module elements**: if `G` is a module Gröbner basis of
`M ≤ ι →₀ MvPolynomial (τ ⊕ σ) R` under `topEquiv (m_τ.sumLex m_σ) ι`, then the preimage of `G`
under `Finsupp.mapRange (rename Sum.inr) (map_zero _)` is a `topEquiv m_σ ι`-module Gröbner basis
of the parameter-free submodule `M.comap (Finsupp.mapRange.linearMap ...)`. -/
theorem IsModuleGroebnerBasis.comap_mapRange_topEquiv_sumLex {τ σ ι R : Type*} [CommSemiring R]
    [LinearOrder ι] {m_τ : MonomialOrder τ} {m_σ : MonomialOrder σ}
    {G : Set (ι →₀ MvPolynomial (τ ⊕ σ) R)}
    {M : Submodule (MvPolynomial (τ ⊕ σ) R) (ι →₀ MvPolynomial (τ ⊕ σ) R)}
    (hG : IsModuleGroebnerBasis (topEquiv (m_τ.sumLex m_σ) ι) G M) :
    let mapInr : (ι →₀ MvPolynomial σ R) →ₛₗ[(rename (R := R) Sum.inr).toRingHom]
        (ι →₀ MvPolynomial (τ ⊕ σ) R) :=
      Finsupp.mapRange.linearMap (rename (R := R) Sum.inr).toRingHom.toSemilinearMap
    IsModuleGroebnerBasis (topEquiv m_σ ι)
      (Finsupp.mapRange (rename (R := R) Sum.inr) (map_zero _) ⁻¹' G)
      (M.comap mapInr) := by
  classical
  intro mapInr
  let μ := topEquiv (m_τ.sumLex m_σ) ι
  let μ_σ := topEquiv m_σ ι
  let killInl : MvPolynomial (τ ⊕ σ) R →ₐ[R] MvPolynomial σ R :=
    killCompl Sum.inr_injective
  let π : (ι →₀ MvPolynomial (τ ⊕ σ) R) →ₛₗ[killInl.toRingHom] (ι →₀ MvPolynomial σ R) :=
    Finsupp.mapRange.linearMap killInl.toRingHom.toSemilinearMap
  have hπ_inr (s : ι →₀ MvPolynomial σ R) :
      π (s.mapRange (rename (R := R) (Sum.inr : σ → τ ⊕ σ)) (map_zero _)) = s :=
    Finsupp.ext fun u ↦ killCompl_rename_app Sum.inr_injective (s u)
  let G_σ : Set (ι →₀ MvPolynomial σ R) :=
    Finsupp.mapRange (rename (R := R) Sum.inr) (map_zero _) ⁻¹' G
  refine isModuleGroebnerBasis_iff.2 ⟨fun g hg ↦ hG.subset hg,
    le_antisymm ?_ (Submodule.span_mono (Set.image_mono fun g hg ↦ hG.subset hg))⟩
  have hproj : ∀ x ∈ Submodule.span (MvPolynomial (τ ⊕ σ) R) (moduleLeadingTerm μ '' G),
      π x ∈ Submodule.span (MvPolynomial σ R) (moduleLeadingTerm μ_σ '' G_σ) := fun x hx ↦ by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g, hgG, rfl⟩ := hy
      rcases eq_or_ne g 0 with rfl | hg0
      · rw [moduleLeadingTerm_zero, map_zero]; exact zero_mem _
      by_cases hdeg : ↑(moduleDegree μ hg0).1.support ⊆ Set.range (Sum.inr : σ → τ ⊕ σ)
      · have hg_inr :
            (π g).mapRange (rename (R := R) (Sum.inr : σ → τ ⊕ σ)) (map_zero _) = g := by
          refine Finsupp.ext fun u ↦ ?_
          have hvars : ↑(g u).vars ⊆ Set.range (Sum.inr : σ → τ ⊕ σ) := fun w hw ↦ by
            obtain ⟨α, hα, hwα⟩ := (mem_vars_iff_mem_support w).1 hw
            have hle := le_apply_moduleDegree (μ := μ) hg0
              ((mem_moduleSupport_iff (f := g) (p := (α, u))).2 (MvPolynomial.mem_support_iff.1 hα))
            rw [topEquiv_le_iff] at hle
            have hmle : α ≼[m_τ.sumLex m_σ] (moduleDegree μ hg0).1 := by
              rcases hle with hlt | ⟨heq, _⟩
              · exact hlt.le
              · dsimp only at heq; rw [heq]
            exact coe_support_subset_range_inr_of_sumLex_le hmle hdeg hwα
          obtain ⟨q, hq⟩ := exists_rename_eq_of_vars_subset_range (g u) Sum.inr Sum.inr_injective
            hvars
          have hπu : π g u = q := by
            change killInl (g u) = q; rw [← hq]; exact killCompl_rename_app Sum.inr_injective q
          rw [mapRange_rename_inr_apply, hπu, hq]
        have hg_mem : π g ∈ G_σ := by simpa only [G_σ, Set.mem_preimage, hg_inr] using hgG
        have hlt : moduleLeadingTerm μ g =
            (moduleLeadingTerm μ_σ (π g)).mapRange (rename Sum.inr) (map_zero _) := by
          conv_lhs => rw [← hg_inr]
          exact moduleLeadingTerm_topEquiv_mapRange_inr m_τ m_σ (π g)
        rw [hlt, hπ_inr]; exact Submodule.subset_span ⟨π g, hg_mem, rfl⟩
      · have h0 : π (moduleLeadingTerm μ g) = 0 := by
          rw [moduleLeadingTerm_of_ne_zero hg0, moduleMonomial_def]
          refine Finsupp.ext fun u ↦ ?_
          simp only [π, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply,
            Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_apply]
          split_ifs
          · exact killCompl_monomial_eq_zero_of_not_subset Sum.inr_injective _ hdeg
          · exact map_zero _
        rw [h0]; exact zero_mem _
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul _ _ _ hx => rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ hx
  rw [Submodule.span_le, Set.image_subset_iff]
  intro s hs
  have hmem : moduleLeadingTerm μ (mapInr s) ∈
      Submodule.span (MvPolynomial (τ ⊕ σ) R) (moduleLeadingTerm μ '' G) :=
    hG.span_leadingTerm_image ▸ Submodule.subset_span ⟨mapInr s, hs, rfl⟩
  have himg := hproj _ hmem
  change π (moduleLeadingTerm μ (s.mapRange (rename Sum.inr) (map_zero _))) ∈ _ at himg
  rwa [moduleLeadingTerm_topEquiv_mapRange_inr, hπ_inr] at himg

/-- Under `[CommRing R]` and `[WellFoundedGT ι]`, the `Sum.inr`-restricted Gröbner basis generates
the parameter-free submodule `M.comap mapInr`. -/
theorem IsModuleGroebnerBasis.comap_mapRange_topEquiv_sumLex_eq_span {τ σ ι R : Type*}
    [CommRing R] [LinearOrder ι] [WellFoundedGT ι] {m_τ : MonomialOrder τ}
    {m_σ : MonomialOrder σ} {G : Set (ι →₀ MvPolynomial (τ ⊕ σ) R)}
    {M : Submodule (MvPolynomial (τ ⊕ σ) R) (ι →₀ MvPolynomial (τ ⊕ σ) R)}
    (hG : IsModuleGroebnerBasis (topEquiv (m_τ.sumLex m_σ) ι) G M) :
    let mapInr : (ι →₀ MvPolynomial σ R) →ₛₗ[(rename (R := R) Sum.inr).toRingHom]
        (ι →₀ MvPolynomial (τ ⊕ σ) R) :=
      Finsupp.mapRange.linearMap (rename (R := R) Sum.inr).toRingHom.toSemilinearMap
    M.comap mapInr = Submodule.span (MvPolynomial σ R)
      (Finsupp.mapRange (rename (R := R) Sum.inr) (map_zero _) ⁻¹' G) :=
  (hG.comap_mapRange_topEquiv_sumLex).submodule_eq_span (isModuleMonomialOrder_topEquiv m_σ ι)

/-- **Block elimination for parameter-free syzygies**: for `F : Fin n → MvPolynomial (τ ⊕ σ) R`, if
`G` is a `topEquiv (m_τ.sumLex m_σ) (Fin n)`-Gröbner basis of `syzygySubmodule F`, then
`mapRange (rename Sum.inr) _ ⁻¹' G` is a `topEquiv m_σ (Fin n)`-Gröbner basis of the
parameter-free syzygy submodule and generates it over `MvPolynomial σ R`. -/
theorem IsModuleGroebnerBasis.syzygySubmodule_comap_mapRange_topEquiv_sumLex {τ σ R : Type*}
    {n : ℕ} [CommRing R] {m_τ : MonomialOrder τ} {m_σ : MonomialOrder σ}
    {F : Fin n → MvPolynomial (τ ⊕ σ) R} {G : Set (Fin n →₀ MvPolynomial (τ ⊕ σ) R)}
    (hG : IsModuleGroebnerBasis (topEquiv (m_τ.sumLex m_σ) (Fin n)) G (syzygySubmodule F)) :
    let mapInr : (Fin n →₀ MvPolynomial σ R) →ₛₗ[(rename (R := R) Sum.inr).toRingHom]
        (Fin n →₀ MvPolynomial (τ ⊕ σ) R) :=
      Finsupp.mapRange.linearMap (rename (R := R) Sum.inr).toRingHom.toSemilinearMap
    let G_σ := Finsupp.mapRange (rename (R := R) Sum.inr) (map_zero _) ⁻¹' G
    IsModuleGroebnerBasis (topEquiv m_σ (Fin n)) G_σ ((syzygySubmodule F).comap mapInr) ∧
      (syzygySubmodule F).comap mapInr = Submodule.span (MvPolynomial σ R) G_σ :=
  ⟨hG.comap_mapRange_topEquiv_sumLex, hG.comap_mapRange_topEquiv_sumLex_eq_span⟩

/-- **Degree-bounded parameter-free syzygies**: if `m_σ` is degree-compatible and `G` is a
`topEquiv (m_τ.sumLex m_σ) (Fin n)`-Gröbner basis of `syzygySubmodule F`, then the degree-`d`
parameter-free syzygies `(syzygySubmoduleBound F d).comap` are `R`-spanned by the `σ`-monomial
multiples of `G ∩ R[σ]^n` of degree at most `d`. -/
theorem IsModuleGroebnerBasis.syzygySubmoduleBound_comap_mapRange_topEquiv_sumLex_eq_span
    {τ σ R : Type*} {n : ℕ} [CommRing R] {m_τ : MonomialOrder τ} {m_σ : MonomialOrder σ}
    (hm : m_σ.IsDegreeCompatible) {F : Fin n → MvPolynomial (τ ⊕ σ) R}
    {G : Set (Fin n →₀ MvPolynomial (τ ⊕ σ) R)}
    (hG : IsModuleGroebnerBasis (topEquiv (m_τ.sumLex m_σ) (Fin n)) G (syzygySubmodule F))
    (d : ℕ) :
    let mapInrR : (Fin n →₀ MvPolynomial σ R) →ₗ[R] (Fin n →₀ MvPolynomial (τ ⊕ σ) R) :=
      Finsupp.mapRange.linearMap (rename (R := R) Sum.inr).toLinearMap
    let G_σ := Finsupp.mapRange (rename (R := R) Sum.inr) (map_zero _) ⁻¹' G
    (syzygySubmoduleBound F d).comap mapInrR =
      Submodule.span R {v ∈ monomialGenSet G_σ | ∀ i, (v i).totalDegree ≤ d} := by
  classical
  intro mapInrR G_σ
  have hdeg_ren (p : MvPolynomial σ R) :
      (rename (R := R) (Sum.inr : σ → τ ⊕ σ) p).totalDegree = p.totalDegree := by
    rw [totalDegree, totalDegree, support_rename_of_injective Sum.inr_injective, Finset.sup_image]
    refine Finset.sup_congr rfl fun e _ ↦ ?_
    change (e.mapDomain (Sum.inr : σ → τ ⊕ σ)).sum (fun _ k ↦ k) = e.sum (fun _ k ↦ k)
    exact Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
  ext s
  have hmem : s ∈ (syzygySubmoduleBound F d).comap mapInrR ↔
      s ∈ (syzygySubmodule F).comap
          (Finsupp.mapRange.linearMap (rename (R := R) Sum.inr).toRingHom.toSemilinearMap) ∧
        ∀ i, (s i).totalDegree ≤ d := by
    simp only [Submodule.mem_comap, mem_syzygySubmoduleBound_iff, mapInrR,
      Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, AlgHom.toLinearMap_apply]
    exact and_congr_right fun _ ↦ forall_congr' fun i ↦ by rw [hdeg_ren]
  exact hmem.trans
    (MvPolynomial.submodule_bound_eq_span_deg hm hG.comap_mapRange_topEquiv_sumLex d s)

/-- **Sharpness witness for `potEquiv` failure in parameter elimination**: over `ℚ[k, x₀, x₁]`
for `F = ![x₀, k + x₁, k]`, `G = {(k, 0, -x₀), (-x₁, x₀ + k, -x₀ - k - x₁), (0, k, -(k + x₁))}`
is a `potEquiv (m_τ.sumLex m_σ) (Fin 3)`-module Gröbner basis of `syzygySubmodule F`, yet its
parameter-free restriction is empty while `(-x₁, x₀, -x₀)` is a nonzero parameter-free syzygy. -/
theorem exists_not_comap_isModuleGroebnerBasis_potEquiv_sumLex
    (m_τ : MonomialOrder Unit) (m_σ : MonomialOrder (Fin 2)) :
    ∃ (F : Fin 3 → MvPolynomial (Unit ⊕ Fin 2) ℚ)
      (G : Set (Fin 3 →₀ MvPolynomial (Unit ⊕ Fin 2) ℚ))
      (s : Fin 3 →₀ MvPolynomial (Fin 2) ℚ),
      IsModuleGroebnerBasis (potEquiv (m_τ.sumLex m_σ) (Fin 3)) G (syzygySubmodule F) ∧
        Finsupp.mapRange (rename (R := ℚ) (Sum.inr : Fin 2 → Unit ⊕ Fin 2)) (map_zero _) ⁻¹'
            G = ∅ ∧
        s ≠ 0 ∧ s.mapRange (rename (R := ℚ) Sum.inr) (map_zero _) ∈ syzygySubmodule F := by
  classical
  let k : MvPolynomial (Unit ⊕ Fin 2) ℚ := X (Sum.inl ())
  let x0 : MvPolynomial (Unit ⊕ Fin 2) ℚ := X (Sum.inr 0)
  let x1 : MvPolynomial (Unit ⊕ Fin 2) ℚ := X (Sum.inr 1)
  let F : Fin 3 → MvPolynomial (Unit ⊕ Fin 2) ℚ := ![x0, k + x1, k]
  let g1 : Fin 3 →₀ MvPolynomial (Unit ⊕ Fin 2) ℚ := Finsupp.equivFunOnFinite.symm ![k, 0, -x0]
  let g2 : Fin 3 →₀ MvPolynomial (Unit ⊕ Fin 2) ℚ :=
    Finsupp.equivFunOnFinite.symm ![-x1, x0 + k, -x0 - k - x1]
  let g3 : Fin 3 →₀ MvPolynomial (Unit ⊕ Fin 2) ℚ :=
    Finsupp.equivFunOnFinite.symm ![0, k, -(k + x1)]
  let G : Set (Fin 3 →₀ MvPolynomial (Unit ⊕ Fin 2) ℚ) := {g1, g2, g3}
  let μ := potEquiv (m_τ.sumLex m_σ) (Fin 3)
  let m := m_τ.sumLex m_σ
  have hg1_syz : g1 ∈ syzygySubmodule F := by
    rw [mem_syzygySubmodule_iff_fintype_sum, Fin.sum_univ_three]; simp [g1, F]; ring
  have hg2_syz : g2 ∈ syzygySubmodule F := by
    rw [mem_syzygySubmodule_iff_fintype_sum, Fin.sum_univ_three]; simp [g2, F]; ring
  have hg3_syz : g3 ∈ syzygySubmodule F := by
    rw [mem_syzygySubmodule_iff_fintype_sum, Fin.sum_univ_three]; simp [g3, F]; ring
  have hg1_ne : g1 ≠ 0 := fun h ↦ by
    simpa [g1, k] using congrArg (fun v : Fin 3 →₀ MvPolynomial (Unit ⊕ Fin 2) ℚ ↦ v 0) h
  have hg2_ne : g2 ≠ 0 := fun h ↦ by
    simpa [g2, x1] using congrArg (fun v : Fin 3 →₀ MvPolynomial (Unit ⊕ Fin 2) ℚ ↦ v 0) h
  have hg3_ne : g3 ≠ 0 := fun h ↦ by
    simpa [g3, k] using congrArg (fun v : Fin 3 →₀ MvPolynomial (Unit ⊕ Fin 2) ℚ ↦ v 1) h
  have hpot_deg {v : Fin 3 →₀ MvPolynomial (Unit ⊕ Fin 2) ℚ} (hv : v ≠ 0) {u : Fin 3}
      (hu : v u ≠ 0) (hmin : ∀ w : Fin 3, w < u → v w = 0) :
      moduleDegree μ hv = (m.degree (v u), u) := by
    rw [moduleDegree_eq_iff]
    refine ⟨mem_moduleSupport_iff.2 (MvPolynomial.mem_support_iff.1 (m.degree_mem_support hu)),
      fun ⟨α, w⟩ hmem ↦ ?_⟩
    rw [mem_moduleSupport_iff, moduleCoeff_def] at hmem
    rcases lt_trichotomy u w with huw | rfl | hwu
    · exact potEquiv_le_iff.2 (Or.inl huw)
    · exact potEquiv_le_iff.2 (Or.inr ⟨rfl, m.le_degree (MvPolynomial.mem_support_iff.2 hmem)⟩)
    · exact absurd (hmin w hwu) fun hw0 ↦ hmem (by simp [hw0])
  have hg1_deg : moduleDegree μ hg1_ne = (Finsupp.single (Sum.inl ()) 1, 0) := by
    rw [hpot_deg hg1_ne (u := 0) (by simp [g1, k]) (fun w hw ↦ absurd hw (Fin.not_lt_zero w))]
    simp [g1, k, m.degree_X]
  have hg2_deg : moduleDegree μ hg2_ne = (Finsupp.single (Sum.inr 1) 1, 0) := by
    rw [hpot_deg hg2_ne (u := 0) (by simp [g2, x1]) (fun w hw ↦ absurd hw (Fin.not_lt_zero w))]
    simp [g2, x1, m.degree_X]
  have hg3_deg : moduleDegree μ hg3_ne = (Finsupp.single (Sum.inl ()) 1, 1) := by
    rw [hpot_deg hg3_ne (u := 1) (by simp [g3, k]) fun w hw ↦ by
      have hw0 : w = 0 := by omega
      subst hw0; simp [g3]]
    simp [g3, k, m.degree_X]
  have hGB : IsModuleGroebnerBasis μ G (syzygySubmodule F) := by
    refine (isModuleGroebnerBasis_iff_forall_exists_moduleDegree_dvd fun g _ hg0 ↦
      isUnit_iff_ne_zero.2 (moduleLeadingCoeff_ne_zero_iff.2 hg0)).2 ⟨?_, fun h hh hh0 ↦ ?_⟩
    · rintro _ (rfl | rfl | rfl) <;> assumption
    · rw [mem_syzygySubmodule_iff_fintype_sum, Fin.sum_univ_three] at hh
      change h 0 * x0 + h 1 * (k + x1) + h 2 * k = 0 at hh
      let ev : MvPolynomial (Unit ⊕ Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 1) ℚ :=
        aeval (Sum.elim (fun _ ↦ 0) ![X 0, 0])
      by_cases ha : h 0 ≠ 0
      · have hevh := congrArg ev hh
        simp only [ev, map_add, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr,
          Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, mul_zero, k, x0, x1] at hevh
        have ha0 : ev (h 0) = 0 := (mul_eq_zero.1 hevh).resolve_right (X_ne_zero 0)
        have hdeg_h : moduleDegree μ hh0 = (m.degree (h 0), 0) :=
          hpot_deg hh0 ha fun w hw ↦ absurd hw (Fin.not_lt_zero w)
        have hnot_all_x0 :
            m.degree (h 0) (Sum.inl ()) ≠ 0 ∨ m.degree (h 0) (Sum.inr 1) ≠ 0 := by
          by_contra hzero; push Not at hzero
          let r := m.degree (h 0) (Sum.inr 0)
          have hdeg_eq : m.degree (h 0) = Finsupp.single (Sum.inr 0) r := by
            ext w; rcases w with u | j
            · cases u; simp [hzero.1]
            · fin_cases j <;> simp [r, hzero.2]
          have hc0 : (ev (h 0)).coeff (Finsupp.single 0 r) = (h 0).coeff (m.degree (h 0)) := by
            conv_lhs => rw [(h 0).as_sum, map_sum, coeff_sum]
            rw [Finset.sum_eq_single (m.degree (h 0))]
            · rw [hdeg_eq, aeval_monomial, algebraMap_eq, Finsupp.prod_single_index (by simp)]
              simp [C_mul_X_pow_eq_monomial]
            · intro α _ hne
              by_cases h12 : α (Sum.inl ()) = 0 ∧ α (Sum.inr 1) = 0
              · have hα : α = Finsupp.single (Sum.inr 0) (α (Sum.inr 0)) := by
                  ext w; rcases w with u | j
                  · cases u; simp [h12.1]
                  · fin_cases j <;> simp [h12.2]
                have hne' : α (Sum.inr 0) ≠ r := fun hr ↦ hne (by rw [hα, hdeg_eq, hr])
                have hsne : Finsupp.single (0 : Fin 1) (α (Sum.inr 0)) ≠ Finsupp.single 0 r :=
                  fun heq ↦ hne' (by simpa using congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) heq)
                rw [hα, aeval_monomial, algebraMap_eq, Finsupp.prod_single_index (by simp)]
                simp [C_mul_X_pow_eq_monomial, coeff_monomial, hsne]
              · have hev0 : ev (monomial α ((h 0).coeff α)) = 0 := by
                  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
                  rcases not_and_or.1 h12 with h1 | h2
                  · rw [Finset.prod_eq_zero (Finsupp.mem_support_iff.2 h1)
                      (by simp [zero_pow h1])]; simp
                  · rw [Finset.prod_eq_zero (Finsupp.mem_support_iff.2 h2)
                      (by simp [zero_pow h2])]; simp
                simp [hev0]
            · intro hnot; exact absurd (m.degree_mem_support ha) hnot
          rw [ha0, AddMonoidAlgebra.coeff_zero] at hc0
          exact (m.leadingCoeff_ne_zero_iff.2 ha) hc0.symm
        rcases hnot_all_x0 with hk_pos | hx1_pos
        · refine ⟨g1, Set.mem_insert _ _, hg1_ne, by rw [hg1_deg, hdeg_h], ?_⟩
          rw [hg1_deg, hdeg_h]; intro w; simp only [Finsupp.single_apply]; split_ifs with hw
          · exact hw ▸ Nat.pos_of_ne_zero hk_pos
          · exact Nat.zero_le _
        · refine ⟨g2, Set.mem_insert_of_mem _ (Set.mem_insert _ _), hg2_ne,
            by rw [hg2_deg, hdeg_h], ?_⟩
          rw [hg2_deg, hdeg_h]; intro w; simp only [Finsupp.single_apply]; split_ifs with hw
          · exact hw ▸ Nat.pos_of_ne_zero hx1_pos
          · exact Nat.zero_le _
      · push Not at ha
        have hb : h 1 ≠ 0 := fun hb0 ↦ hh0 (Finsupp.ext fun j ↦ by
          have hc0 : h 2 * k = 0 := by simpa [ha, hb0] using hh
          have h20 : h 2 = 0 := (mul_eq_zero.1 hc0).resolve_right (X_ne_zero _)
          fin_cases j <;> assumption)
        have hsp := congrArg (specializeParam (fun _ : Unit ↦ (0 : ℚ))) hh
        have hk_sp : specializeParam (fun _ : Unit ↦ (0 : ℚ)) k = 0 := by simp [k]
        have hx1_sp : specializeParam (fun _ : Unit ↦ (0 : ℚ)) x1 = X 1 := by simp [x1]
        rw [ha, zero_mul, zero_add, map_add, map_mul, map_add, map_mul, hk_sp, hx1_sp,
          zero_add, mul_zero, add_zero] at hsp
        have hb_sp : specializeParam (fun _ : Unit ↦ (0 : ℚ)) (h 1) = 0 :=
          (mul_eq_zero.1 hsp).resolve_right (X_ne_zero 1)
        have hk_pos : m.degree (h 1) (Sum.inl ()) ≠ 0 := by
          intro h0
          let β := (m.degree (h 1)).comapDomain Sum.inr Sum.inr_injective.injOn
          have hβ_eq : β.mapDomain Sum.inr = m.degree (h 1) := by
            ext w; rcases w with u | j
            · cases u; rw [h0, Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
            · simp [β, Sum.inr_injective]
          have hc0 : (specializeParam (fun _ : Unit ↦ (0 : ℚ)) (h 1)).coeff β =
              (h 1).coeff (m.degree (h 1)) := by
            conv_lhs => rw [(h 1).as_sum, map_sum, coeff_sum]
            rw [Finset.sum_eq_single (m.degree (h 1))]
            · rw [← hβ_eq, ← rename_monomial Sum.inr, specializeParam_rename_inr]
              simp [coeff_monomial]
            · intro α _ hne
              by_cases hα0 : α (Sum.inl ()) = 0
              · let α' := α.comapDomain Sum.inr Sum.inr_injective.injOn
                have hα' : α'.mapDomain Sum.inr = α := by
                  ext w; rcases w with u | j
                  · cases u; rw [hα0, Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
                  · simp [α', Sum.inr_injective]
                have hne' : α' ≠ β := fun h ↦ hne (by rw [← hα', ← hβ_eq, h])
                rw [← hα', ← rename_monomial Sum.inr, specializeParam_rename_inr, coeff_monomial,
                  ite_eq_right_iff.2 (fun h ↦ absurd h hne')]
              · have hsp0 : specializeParam (fun _ : Unit ↦ (0 : ℚ))
                    (monomial α ((h 1).coeff α)) = 0 := by
                  rw [specializeParam_def, aeval_monomial, algebraMap_eq, Finsupp.prod,
                    Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hα0)
                      (by simp [zero_pow hα0])]; simp
                simp [hsp0]
            · intro hnot; exact absurd (m.degree_mem_support hb) hnot
          rw [hb_sp, AddMonoidAlgebra.coeff_zero] at hc0
          exact (m.leadingCoeff_ne_zero_iff.2 hb) hc0.symm
        have hdeg_h : moduleDegree μ hh0 = (m.degree (h 1), 1) :=
          hpot_deg hh0 hb fun w hw ↦ by
            have hw0 : w = 0 := by omega
            subst hw0; exact ha
        refine ⟨g3, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)),
          hg3_ne, by rw [hg3_deg, hdeg_h], ?_⟩
        rw [hg3_deg, hdeg_h]; intro w; simp only [Finsupp.single_apply]; split_ifs with hw
        · exact hw ▸ Nat.pos_of_ne_zero hk_pos
        · exact Nat.zero_le _
  let s : Fin 3 →₀ MvPolynomial (Fin 2) ℚ :=
    Finsupp.equivFunOnFinite.symm ![-(X 1), X 0, -X 0]
  have hnot_inl (t : Fin 3 →₀ MvPolynomial (Fin 2) ℚ) (j : Fin 3) :
      (t.mapRange (rename (R := ℚ) (Sum.inr : Fin 2 → Unit ⊕ Fin 2)) (map_zero _) j).coeff
          (Finsupp.single (Sum.inl ()) 1) = 0 := by
    rw [mapRange_rename_inr_apply, ← MvPolynomial.notMem_support_iff,
      support_rename_of_injective Sum.inr_injective]
    rintro hmem; obtain ⟨w, _, hw⟩ := Finset.mem_image.1 hmem
    have h0 := congrArg (fun f : Unit ⊕ Fin 2 →₀ ℕ ↦ f (Sum.inl ())) hw
    rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp)] at h0; simp at h0
  refine ⟨F, G, s, hGB, ?_, fun h0 ↦ by
      simpa [s] using congrArg (fun v : Fin 3 →₀ MvPolynomial (Fin 2) ℚ ↦ v 1) h0, by
    rw [mem_syzygySubmodule_iff_fintype_sum, Fin.sum_univ_three]; simp [s, F, x0, x1]; ring⟩
  ext t; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
  rintro (h1 | h2 | h3)
  · have hc := congrArg (fun v : Fin 3 →₀ MvPolynomial (Unit ⊕ Fin 2) ℚ ↦
      (v 0).coeff (Finsupp.single (Sum.inl ()) 1)) h1
    rw [hnot_inl] at hc; simp [g1, k] at hc
  · have hc := congrArg (fun v : Fin 3 →₀ MvPolynomial (Unit ⊕ Fin 2) ℚ ↦
      (v 1).coeff (Finsupp.single (Sum.inl ()) 1)) h2
    have hne : Finsupp.single (Sum.inr 0 : Unit ⊕ Fin 2) 1 ≠ Finsupp.single (Sum.inl ()) 1 :=
      fun h ↦ by simpa using congrArg (fun f : Unit ⊕ Fin 2 →₀ ℕ ↦ f (Sum.inl ())) h
    rw [hnot_inl] at hc; simp [g2, x0, k, coeff_X, hne] at hc
  · have hc := congrArg (fun v : Fin 3 →₀ MvPolynomial (Unit ⊕ Fin 2) ℚ ↦
      (v 1).coeff (Finsupp.single (Sum.inl ()) 1)) h3
    rw [hnot_inl] at hc; simp [g3, k] at hc

end SyzygyBlockElimination

end MonomialOrder

