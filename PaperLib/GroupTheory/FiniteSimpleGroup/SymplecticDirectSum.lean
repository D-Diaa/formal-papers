/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.FiniteSimpleGroup.SymplecticSubspaces

import PaperLib.LinearAlgebra.BilinearForm.WittExtension
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Direct-Sum Proportion of Nondegenerate Subspaces in Finite Symplectic Spaces

This module proves that in a finite-dimensional nondegenerate alternating bilinear space `(V, B)`
over a finite field `K` of cardinality `q`, for any even integers `e, e' ≥ 2` with
`Module.finrank K V = e + e'`, the proportion of pairs `(U, U')` of nondegenerate subspaces of
dimensions `e` and `e'` forming a direct sum `V = U ⊕ U'` (and also the proportion of complements
`U'` for any fixed `U`) strictly exceeds `1 - 5 / (3 * q)`. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The proof proceeds in four stages:
1. **Graph parametrization**: For `U ∈ B.symplecticNondegenerateSubspaces e` and
   `W := B.orthogonal U`, subspaces `U'` of dimension `e'` disjoint from `U` are in bijection
   with linear maps `A : W →ₗ[K] U` via `A ↦ {w + A w | w ∈ W}`, giving `q ^ (e * e')` such
   complements.
2. **Degeneracy radical bound**: If `B|_{U'}` is degenerate on an even-dimensional subspace `U'`,
   the quotient `U' ⧸ ker (B|_{U'})` carries a nondegenerate alternating form, forcing
   `Even (finrank K (ker (B|_{U'})))` and hence at least `q ^ 2 - 1` nonzero radical vectors.
3. **Fiber double-count**: Counting nonzero radical pairs `(x + A x, A)` across fibers
   `(x, u) ∈ (W \ {0}) × (U \ {0})` yields
   `∑ A, (Nat.card (ker (B|_{graph A})) - 1) =`
   `(q ^ e' - 1) * (q ^ e - 1) * q ^ ((e - 1) * (e' - 1))`,
   which is strictly smaller than `q ^ (e * e' + 1)`.
4. **Proportion bound**: Combining the graph lower bound on good complements `U'` with the
   `QCalculus.qBinomRatio` / `QCalculus.omegaInf` upper bound on
   `Nat.card (B.symplecticNondegenerateSubspaces e')` and Witt transitivity yields the pair bound
   `1 - 5 / (3 * q)`.

## Main definitions

* `PaperLib.LinearMap.BilinForm.graphSubmodule`,
  `PaperLib.LinearMap.BilinForm.graphSubmoduleEquivComplement`: graph subspaces
  `{w + A w | w ∈ W}` and the bijection from `W →ₗ[K] U` to `dim W`-dimensional subspaces
  disjoint from `U`.

## Main results

* `PaperLib.LinearMap.BilinForm.natCard_complementSubspaces`: exact count
  `(Nat.card K) ^ (finrank K U * finrank K W)` of `dim W`-dimensional complements to `U`.
* `PaperLib.LinearMap.BilinForm.even_finrank_ker_restrict`,
  `PaperLib.LinearMap.BilinForm.two_le_finrank_ker_restrict_of_not_nondegenerate`,
  `PaperLib.LinearMap.BilinForm.sq_sub_one_le_natCard_nonzero_ker_of_not_nondegenerate`:
  radical parity and `q ^ 2 - 1` nonzero-radical lower bound for degenerate even-dimensional
  alternating subspaces.
* `PaperLib.LinearMap.BilinForm.mem_ker_restrict_graphSubmodule_iff`,
  `PaperLib.LinearMap.BilinForm.natCard_linearMap_apply_eq_and_orth_eq`,
  `PaperLib.LinearMap.BilinForm.sum_natCard_ker_restrict_graphSubmodule_sub_one`:
  fiber double-counting identity over `(W \ {0}) × (U \ {0})`.
* `PaperLib.LinearMap.BilinForm.real_symplectic_directSum_ineq`,
  `PaperLib.LinearMap.BilinForm.symplectic_nondegenerate_complement_natCard_gt`,
  `PaperLib.LinearMap.BilinForm.symplectic_complement_proportion_gt`,
  `PaperLib.LinearMap.BilinForm.symplectic_directSum_proportion_ge`,
  `PaperLib.LinearMap.BilinForm.stdSymplecticFormZModTwo_directSum_proportion_gt`:
  explicit `1 - 5 / (3 * q)` lower bounds for nondegenerate symplectic direct sums.

## References

* Larry C. Grove, *Classical Groups and Geometric Algebra*, Graduate Studies in Mathematics **39**,
  American Mathematical Society, 2001, DOI `10.1090/gsm/039`.
* S. P. Glasby, Ferdinand Ihringer, and Sam Mattheus, *The proportion of non-degenerate
  complementary subspaces in classical spaces*, Designs, Codes and Cryptography (2023),
  DOI `10.1007/s10623-023-01235-3` (arXiv:2207.04678).
* S. P. Glasby, Alice C. Niemeyer, and Cheryl E. Praeger, *The probability of spanning a classical
  space by two non-degenerate subspaces of complementary dimensions*, Finite Fields and Their
  Applications (2022), DOI `10.1016/j.ffa.2022.102055`.

## Tags

symplectic space, alternating bilinear form, nondegenerate subspace, direct sum, finite field
-/

public section

namespace PaperLib

open _root_.LinearMap (BilinForm)
open _root_.LinearMap.BilinForm
open Module

namespace LinearMap.BilinForm

/-! ### 1. Graph parametrization of complementary subspaces -/

section GraphParametrization

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The graph subspace `{w + A w | w ∈ W}` of a linear map `A : W →ₗ[K] U` inside `V`. -/
def graphSubmodule (U W : Submodule K V) (A : W →ₗ[K] U) : Submodule K V :=
  LinearMap.range (W.subtype + U.subtype.comp A)

/-- Explicit range definition of `graphSubmodule`. -/
theorem graphSubmodule_def (U W : Submodule K V) (A : W →ₗ[K] U) :
    graphSubmodule U W A = LinearMap.range (W.subtype + U.subtype.comp A) := by rfl

/-- Membership characterization for `graphSubmodule`. -/
@[grind =]
theorem mem_graphSubmodule_iff {U W : Submodule K V} {A : W →ₗ[K] U} {v : V} :
    v ∈ graphSubmodule U W A ↔ ∃ w : W, (w : V) + (A w : V) = v := by
  rw [graphSubmodule_def]
  rfl

/-- Canonical element `w + A w` lies in `graphSubmodule U W A`. -/
theorem mem_graphSubmodule_of_mem {U W : Submodule K V} (A : W →ₗ[K] U) (w : W) :
    (w : V) + (A w : V) ∈ graphSubmodule U W A :=
  mem_graphSubmodule_iff.mpr ⟨w, rfl⟩

private lemma graphMap_injective {U W : Submodule K V} (hdisj : Disjoint U W) (A : W →ₗ[K] U) :
    Function.Injective (W.subtype + U.subtype.comp A) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  have hw_eq : (w : V) + (A w : V) = 0 := hw
  have hmem : (w : V) ∈ U := by
    have heq : (w : V) = -(A w : V) := eq_neg_of_add_eq_zero_left hw_eq
    rw [heq]
    exact U.neg_mem (A w).2
  exact Subtype.ext (hdisj.le_bot ⟨hmem, w.2⟩)

/-- Every graph subspace `graphSubmodule U W A` intersects `U` trivially whenever
`Disjoint U W`. -/
theorem inf_graphSubmodule_eq_bot {U W : Submodule K V} (hdisj : Disjoint U W) (A : W →ₗ[K] U) :
    U ⊓ graphSubmodule U W A = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rcases hv with ⟨hvU, hvG⟩
  obtain ⟨w, hw⟩ := mem_graphSubmodule_iff.mp hvG
  have hwU : (w : V) ∈ U := by
    have heq : (w : V) = v - (A w : V) := eq_sub_of_add_eq hw
    rw [heq]
    exact U.sub_mem hvU (A w).2
  have hw0 : w = 0 := Subtype.ext (hdisj.le_bot ⟨hwU, w.2⟩)
  simp [← hw, hw0]

/-- Whenever `U ⊔ W = ⊤`, `U ⊔ graphSubmodule U W A = ⊤` for every `A : W →ₗ[K] U`. -/
theorem sup_graphSubmodule_eq_top {U W : Submodule K V} (hsup : U ⊔ W = ⊤) (A : W →ₗ[K] U) :
    U ⊔ graphSubmodule U W A = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hv : v ∈ U ⊔ W := by rw [hsup]; trivial
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
  refine Submodule.mem_sup.mpr ⟨u - (A ⟨w, hw⟩ : V), U.sub_mem hu (A ⟨w, hw⟩).2,
    w + (A ⟨w, hw⟩ : V), mem_graphSubmodule_of_mem A ⟨w, hw⟩, ?_⟩
  abel

/-- Every graph subspace `graphSubmodule U W A` has dimension `Module.finrank K W` whenever
`Disjoint U W`. -/
theorem finrank_graphSubmodule {U W : Submodule K V} (hdisj : Disjoint U W) (A : W →ₗ[K] U) :
    Module.finrank K (graphSubmodule U W A) = Module.finrank K W := by
  rw [graphSubmodule_def]
  exact LinearMap.finrank_range_of_inj (graphMap_injective hdisj A)

private lemma isCompl_of_finrank_eq_of_inf_eq_bot [FiniteDimensional K V]
    {U W U' : Submodule K V} (hcompl : IsCompl U W)
    (hdim : Module.finrank K U' = Module.finrank K W)
    (hinf : U ⊓ U' = ⊥) : IsCompl U U' := by
  refine ⟨disjoint_iff.mpr hinf, codisjoint_iff.mpr ?_⟩
  apply Submodule.eq_top_of_finrank_eq
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq U W
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq U U'
  rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top K V, finrank_bot, add_zero] at h1
  rw [hinf, finrank_bot, add_zero, hdim] at h2
  omega

/-- Graph bijection between linear maps `W →ₗ[K] U` and subspaces `U' ≤ V` of dimension
`Module.finrank K W` disjoint from `U`, given `IsCompl U W`. -/
noncomputable def graphSubmoduleEquivComplement [FiniteDimensional K V]
    {U W : Submodule K V} (hcompl : IsCompl U W) :
    (W →ₗ[K] U) ≃
      {U' : Submodule K V // Module.finrank K U' = Module.finrank K W ∧ U ⊓ U' = ⊥} where
  toFun A := ⟨graphSubmodule U W A, finrank_graphSubmodule hcompl.disjoint A,
    inf_graphSubmodule_eq_bot hcompl.disjoint A⟩
  invFun U' :=
    let hcompl' := isCompl_of_finrank_eq_of_inf_eq_bot hcompl U'.2.1 U'.2.2
    let e := Submodule.prodEquivOfIsCompl U U'.1 hcompl'
    (-LinearMap.fst K U U'.1).comp (e.symm.toLinearMap.comp W.subtype)
  left_inv A := by
    apply LinearMap.ext
    intro w
    let hcompl' := isCompl_of_finrank_eq_of_inf_eq_bot hcompl
      (finrank_graphSubmodule hcompl.disjoint A) (inf_graphSubmodule_eq_bot hcompl.disjoint A)
    let e := Submodule.prodEquivOfIsCompl U (graphSubmodule U W A) hcompl'
    have he_eq : e (-A w, ⟨(w : V) + (A w : V), mem_graphSubmodule_of_mem A w⟩) = (w : V) := by
      change (-A w : V) + ((w : V) + (A w : V)) = (w : V)
      abel
    have hsymm : e.symm (w : V) = (-A w, ⟨(w : V) + (A w : V), mem_graphSubmodule_of_mem A w⟩) :=
      (e.symm_apply_eq).mpr he_eq.symm
    change -(e.symm (w : V)).1 = A w
    rw [hsymm]
    simp
  right_inv U' := by
    apply Subtype.ext
    let hcompl' := isCompl_of_finrank_eq_of_inf_eq_bot hcompl U'.2.1 U'.2.2
    let e := Submodule.prodEquivOfIsCompl U U'.1 hcompl'
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨w, rfl⟩
      have he_apply : ((e.symm (w : V)).1 : V) + ((e.symm (w : V)).2 : V) = (w : V) :=
        e.apply_symm_apply (w : V)
      have hsum : (w : V) + ((-(e.symm (w : V)).1 : U) : V) = ((e.symm (w : V)).2 : V) := by
        simp only [NegMemClass.coe_neg]
        conv_lhs => arg 1; rw [← he_apply]
        abel
      change (w : V) + ((-(e.symm (w : V)).1 : U) : V) ∈ U'.1
      rw [hsum]
      exact (e.symm (w : V)).2.2
    · rw [finrank_graphSubmodule hcompl.disjoint, U'.2.1]

/-- Coercion of `graphSubmoduleEquivComplement` returns `graphSubmodule U W A`. -/
@[simp]
theorem coe_graphSubmoduleEquivComplement_apply [FiniteDimensional K V]
    {U W : Submodule K V} (hcompl : IsCompl U W) (A : W →ₗ[K] U) :
    (graphSubmoduleEquivComplement hcompl A : Submodule K V) = graphSubmodule U W A := by rfl

/-- The `Nat.card` of subspaces `U' ≤ V` of dimension `Module.finrank K W` disjoint from `U`
equals `(Nat.card K) ^ (finrank K U * finrank K W)` whenever `IsCompl U W`. -/
theorem natCard_complementSubspaces [FiniteDimensional K V]
    {U W : Submodule K V} (hcompl : IsCompl U W) :
    Nat.card {U' : Submodule K V // Module.finrank K U' = Module.finrank K W ∧ U ⊓ U' = ⊥} =
      (Nat.card K) ^ (Module.finrank K U * Module.finrank K W) := by
  rw [← Nat.card_congr (graphSubmoduleEquivComplement hcompl),
    Module.natCard_eq_pow_finrank (K := K), Module.finrank_linearMap, mul_comm]

end GraphParametrization

/-! ### 2. Degeneracy lower bound via radical parity -/

section DegeneracyRadical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- For an alternating form `B` on an even-dimensional subspace `U'`, the kernel
`LinearMap.ker (B.restrict U')` also has even dimension. -/
theorem even_finrank_ker_restrict [FiniteDimensional K V] {B : BilinForm K V} (hB : B.IsAlt)
    {U' : Submodule K V} (he' : Even (Module.finrank K U')) :
    Even (Module.finrank K (LinearMap.ker (B.restrict U'))) := by
  have hAltU' : (B.restrict U').IsAlt := fun x ↦ hB x
  have hReflU' : (B.restrict U').IsRefl := hAltU'.isRefl
  have hQ_nd : hReflU'.quotientKer.Nondegenerate := hReflU'.nondegenerate_quotientKer
  have hQ_alt : hReflU'.quotientKer.IsAlt := hReflU'.isAlt_quotientKer_iff.mpr hAltU'
  have hQ_even : Even (Module.finrank K (U' ⧸ LinearMap.ker (B.restrict U'))) :=
    hQ_alt.even_finrank hQ_nd
  have hsum := (LinearMap.ker (B.restrict U')).finrank_quotient_add_finrank
  obtain ⟨a, ha⟩ := he'
  obtain ⟨b, hb⟩ := hQ_even
  refine ⟨a - b, ?_⟩
  omega

/-- If `B` is alternating and `B.restrict U'` is degenerate on an even-dimensional subspace `U'`,
then `2 ≤ Module.finrank K (LinearMap.ker (B.restrict U'))`. -/
theorem two_le_finrank_ker_restrict_of_not_nondegenerate [FiniteDimensional K V]
    {B : BilinForm K V} (hB : B.IsAlt) {U' : Submodule K V} (he' : Even (Module.finrank K U'))
    (hdeg : ¬ (B.restrict U').Nondegenerate) :
    2 ≤ Module.finrank K (LinearMap.ker (B.restrict U')) := by
  have hAltU' : (B.restrict U').IsAlt := fun x ↦ hB x
  have hReflU' : (B.restrict U').IsRefl := hAltU'.isRefl
  have hnotSep : ¬ (B.restrict U').SeparatingLeft := by
    rwa [← LinearMap.IsRefl.nondegenerate_iff_separatingLeft hReflU']
  have hkerNe : LinearMap.ker (B.restrict U') ≠ ⊥ := by
    intro hbot
    apply hnotSep
    intro x hx
    have hmem : x ∈ LinearMap.ker (B.restrict U') := LinearMap.mem_ker.mpr (LinearMap.ext hx)
    rw [hbot] at hmem
    exact hmem
  have _ : Nontrivial (LinearMap.ker (B.restrict U')) := Submodule.nontrivial_iff_ne_bot.mpr hkerNe
  have hpos : 0 < Module.finrank K (LinearMap.ker (B.restrict U')) := Module.finrank_pos
  obtain ⟨m, hm⟩ := even_finrank_ker_restrict hB he'
  omega

private lemma natCard_ne_zero (M : Type*) [Zero M] [Finite M] :
    Nat.card {x : M // x ≠ 0} = Nat.card M - 1 := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    show (Finset.univ.filter fun x : M ↦ x ≠ 0) = Finset.univ.erase 0 by
      ext x; simp [Finset.mem_erase],
    Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]

/-- Over a finite field `K`, any degenerate restriction `B.restrict U'` on an even-dimensional
subspace `U'` has at least `|K| ^ 2 - 1` nonzero radical vectors. -/
theorem sq_sub_one_le_natCard_nonzero_ker_of_not_nondegenerate [Finite K] [FiniteDimensional K V]
    {B : BilinForm K V} (hB : B.IsAlt) {U' : Submodule K V} (he' : Even (Module.finrank K U'))
    (hdeg : ¬ (B.restrict U').Nondegenerate) :
    (Nat.card K) ^ 2 - 1 ≤ Nat.card {v : LinearMap.ker (B.restrict U') // v ≠ 0} := by
  have _ : Finite K := inferInstance
  have _ : Finite (LinearMap.ker (B.restrict U')) := Module.finite_of_finite K
  rw [natCard_ne_zero, Module.natCard_eq_pow_finrank (K := K) (V := LinearMap.ker (B.restrict U'))]
  have h2le : 2 ≤ Module.finrank K (LinearMap.ker (B.restrict U')) :=
    two_le_finrank_ker_restrict_of_not_nondegenerate hB he' hdeg
  have hpow : (Nat.card K) ^ 2 ≤
      (Nat.card K) ^ Module.finrank K (LinearMap.ker (B.restrict U')) :=
    Nat.pow_le_pow_right Finite.card_pos h2le
  omega

end DegeneracyRadical

/-! ### 3. Fiber double-count over `(W \ {0}) × (U \ {0})` -/

section FiberDoubleCount

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Characterization of radical vectors in `graphSubmodule U (B.orthogonal U) A` under a reflexive
bilinear form `B`. -/
theorem mem_ker_restrict_graphSubmodule_iff {B : BilinForm K V} (hB : B.IsRefl)
    {U : Submodule K V} (A : B.orthogonal U →ₗ[K] U) (x : B.orthogonal U) :
    (⟨(x : V) + (A x : V), mem_graphSubmodule_of_mem A x⟩ :
        graphSubmodule U (B.orthogonal U) A) ∈
      LinearMap.ker (B.restrict (graphSubmodule U (B.orthogonal U) A)) ↔
      ∀ y : B.orthogonal U, B (x : V) (y : V) + B (A x : V) (A y : V) = 0 := by
  rw [LinearMap.mem_ker, LinearMap.ext_iff]
  constructor
  · intro h y
    have hy := h ⟨(y : V) + (A y : V), mem_graphSubmodule_of_mem A y⟩
    simp only [restrict_apply, LinearMap.domRestrict_apply, LinearMap.zero_apply] at hy
    have h1 : B (x : V) (A y : V) = 0 := hB _ _ (mem_orthogonal_iff.mp x.2 _ (A y).2)
    have h2 : B (A x : V) (y : V) = 0 := mem_orthogonal_iff.mp y.2 _ (A x).2
    simpa [map_add, LinearMap.add_apply, h1, h2] using hy
  · intro h y'
    obtain ⟨y, hy⟩ := mem_graphSubmodule_iff.mp y'.2
    have hy' : y' = ⟨(y : V) + (A y : V), mem_graphSubmodule_of_mem A y⟩ := Subtype.ext hy.symm
    rw [hy']
    simp only [restrict_apply, LinearMap.domRestrict_apply, LinearMap.zero_apply]
    have h1 : B (x : V) (A y : V) = 0 := hB _ _ (mem_orthogonal_iff.mp x.2 _ (A y).2)
    have h2 : B (A x : V) (y : V) = 0 := mem_orthogonal_iff.mp y.2 _ (A x).2
    simpa [map_add, LinearMap.add_apply, h1, h2] using h y

private lemma exists_linearMap_apply_eq_one {M : Type*} [AddCommGroup M] [Module K M]
    {x : M} (hx : x ≠ 0) : ∃ α : M →ₗ[K] K, α x = 1 := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (K ∙ x)
  let e := (K ∙ x).prodEquivOfIsCompl C hC
  let φ : (K ∙ x) ≃ₗ[K] K := LinearEquiv.coord K M x hx
  refine ⟨φ.toLinearMap.comp ((LinearMap.fst K (K ∙ x) C).comp e.symm.toLinearMap), ?_⟩
  have he : e (⟨x, Submodule.mem_span_singleton_self x⟩, 0) = x := by
    change x + (0 : M) = x
    exact add_zero x
  have hsymm : e.symm x = (⟨x, Submodule.mem_span_singleton_self x⟩, 0) :=
    (e.symm_apply_eq).mpr he.symm
  simp [hsymm, φ, LinearEquiv.coord_self]

/-- Exact fiber count: for fixed nonzero `x ∈ W` and `u ∈ U`, the `Nat.card` of linear maps
`A : W →ₗ[K] U` satisfying `A x = u` and `∀ y ∈ W, B x y + B u (A y) = 0` is
`(Nat.card K) ^ ((finrank K U - 1) * (finrank K W - 1))`. -/
theorem natCard_linearMap_apply_eq_and_orth_eq [FiniteDimensional K V]
    {B : BilinForm K V} (hB : B.IsAlt) {U : Submodule K V}
    (hU_nd : (B.restrict U).Nondegenerate) {x : B.orthogonal U} (hx : x ≠ 0)
    {u : U} (hu : u ≠ 0) :
    Nat.card {A : B.orthogonal U →ₗ[K] U //
        A x = u ∧ ∀ y : B.orthogonal U, B (x : V) (y : V) + B (u : V) (A y : V) = 0} =
      (Nat.card K) ^ ((Module.finrank K U - 1) * (Module.finrank K (B.orthogonal U) - 1)) := by
  let W := B.orthogonal U
  -- Step 1: Build the linear functionals `φ_x` and `ψ_u` and a basepoint solution `A₀`.
  let φ_x : W →ₗ[K] K :=
    { toFun := fun y ↦ -B (x : V) (y : V)
      map_add' := fun y₁ y₂ ↦ by simp only [Submodule.coe_add, map_add, neg_add]
      map_smul' := fun c y ↦ by simp only [Submodule.coe_smul, map_smul, smul_eq_mul, mul_neg,
        RingHom.id_apply] }
  let ψ_u : U →ₗ[K] K :=
    { toFun := fun w ↦ B (u : V) (w : V)
      map_add' := fun w₁ w₂ ↦ by simp only [Submodule.coe_add, map_add]
      map_smul' := fun c w ↦ by simp only [Submodule.coe_smul, map_smul, smul_eq_mul,
        RingHom.id_apply] }
  have hv₀ : ∃ v₀ : U, B (u : V) (v₀ : V) = -1 := by
    have ⟨v₁, hv₁⟩ : ∃ v₁ : U, B (u : V) (v₁ : V) ≠ 0 := by
      by_contra! h0
      exact hu (hU_nd.1 u h0)
    refine ⟨(-(B (u : V) (v₁ : V))⁻¹) • v₁, ?_⟩
    simp only [Submodule.coe_smul, map_smul, smul_eq_mul, neg_mul, inv_mul_cancel₀ hv₁]
  obtain ⟨v₀, hv₀⟩ := hv₀
  obtain ⟨α, hα⟩ := exists_linearMap_apply_eq_one (K := K) hx
  let A₀ : W →ₗ[K] U :=
    { toFun := fun y ↦ α y • u + (-φ_x y) • v₀
      map_add' := fun y₁ y₂ ↦ by
        simp only [map_add, add_smul, neg_add]
        abel
      map_smul' := fun c y ↦ by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
        congr 2
        ring }
  have hA₀_x : A₀ x = u := by
    have hφx : φ_x x = 0 := by
      change -B (x : V) (x : V) = 0
      simp only [hB (x : V), neg_zero]
    simp [A₀, hα, hφx]
  have hA₀_orth : ∀ y : W, B (x : V) (y : V) + B (u : V) (A₀ y : V) = 0 := by
    intro y
    change B (x : V) (y : V) + B (u : V) ((α y • u + (-φ_x y) • v₀ : U) : V) = 0
    simp only [Submodule.coe_add, Submodule.coe_smul, map_add, map_smul, smul_eq_mul,
      hB (u : V), hv₀, mul_zero, zero_add]
    change B (x : V) (y : V) + (- -B (x : V) (y : V)) * -1 = 0
    ring
  -- Step 2: Translate by `A₀` and factor through `W ⧸ (K ∙ x)` into `ker ψ_u`.
  let eShift : {A : W →ₗ[K] U // A x = u ∧ ∀ y : W, B (x : V) (y : V) + B (u : V) (A y : V) = 0} ≃
      {D : W →ₗ[K] U // D x = 0 ∧ ψ_u.comp D = 0} :=
    { toFun := fun A ↦ ⟨A.1 - A₀, by
        rw [LinearMap.sub_apply, A.2.1, hA₀_x, sub_self], by
        ext y
        simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.zero_apply, ψ_u,
          LinearMap.coe_mk, AddHom.coe_mk, map_sub]
        have h1 := A.2.2 y
        have h2 := hA₀_orth y
        change B (u : V) (A.1 y : V) - B (u : V) (A₀ y : V) = 0
        linear_combination h1 - h2⟩
      invFun := fun D ↦ ⟨D.1 + A₀, by
        rw [LinearMap.add_apply, D.2.1, hA₀_x, zero_add], fun y ↦ by
        have hD := LinearMap.congr_fun D.2.2 y
        simp only [LinearMap.comp_apply, LinearMap.zero_apply, ψ_u, LinearMap.coe_mk,
          AddHom.coe_mk] at hD
        have h2 := hA₀_orth y
        change B (x : V) (y : V) + B (u : V) ((D.1 y + A₀ y : U) : V) = 0
        simp only [Submodule.coe_add, map_add]
        linear_combination h2 + hD⟩
      left_inv := fun A ↦ Subtype.ext (sub_add_cancel A.1 A₀)
      right_inv := fun D ↦ Subtype.ext (add_sub_cancel_right D.1 A₀) }
  let eQuot : {D : W →ₗ[K] U // D x = 0 ∧ ψ_u.comp D = 0} ≃
      ((W ⧸ (K ∙ x)) →ₗ[K] LinearMap.ker ψ_u) :=
    { toFun := fun D ↦
        (K ∙ x).liftQ
          (D.1.codRestrict (LinearMap.ker ψ_u) fun w ↦
            LinearMap.mem_ker.mpr (LinearMap.congr_fun D.2.2 w))
          (by
            rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
            exact Subtype.ext D.2.1)
      invFun := fun E ↦
        ⟨(LinearMap.ker ψ_u).subtype.comp (E.comp (K ∙ x).mkQ), by
          have hq0 : (K ∙ x).mkQ x = 0 := LinearMap.mem_ker.mp (by
            rw [Submodule.ker_mkQ]
            exact Submodule.mem_span_singleton_self x)
          simp [hq0], by
          ext w
          simp⟩
      left_inv := fun D ↦ by
        apply Subtype.ext
        ext w
        rfl
      right_inv := fun E ↦ by
        apply LinearMap.ext
        intro q
        obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective (K ∙ x) q
        rfl }
  -- Step 3: Compute the dimensions of `W ⧸ (K ∙ x)` and `ker ψ_u`.
  have hW_dim : Module.finrank K (W ⧸ (K ∙ x)) = Module.finrank K W - 1 := by
    have hsum := (K ∙ x).finrank_quotient_add_finrank
    have hline : Module.finrank K (K ∙ x) = 1 := finrank_span_singleton hx
    dsimp only [W] at hsum ⊢
    omega
  have hker_dim : Module.finrank K (LinearMap.ker ψ_u) = Module.finrank K U - 1 := by
    have hrange : LinearMap.range ψ_u = ⊤ := by
      rw [eq_top_iff]
      intro c _
      refine ⟨(-c) • v₀, ?_⟩
      change B (u : V) (((-c) • v₀ : U) : V) = c
      simp only [Submodule.coe_smul, map_smul, smul_eq_mul, hv₀, mul_neg, mul_one, neg_neg]
    have hrk := LinearMap.finrank_range_add_finrank_ker ψ_u
    have hrf : Module.finrank K (LinearMap.range ψ_u) = 1 := by
      rw [hrange, finrank_top, Module.finrank_self]
    omega
  rw [Nat.card_congr (eShift.trans eQuot), Module.natCard_eq_pow_finrank (K := K),
    Module.finrank_linearMap, hW_dim, hker_dim, mul_comm]

/-- Double-counting identity across all linear maps `A : B.orthogonal U →ₗ[K] U`:
`∑ A, (Nat.card (ker (B|_{graph A})) - 1) = (q^e' - 1) * (q^e - 1) * q^((e-1)*(e'-1))`. -/
theorem sum_natCard_ker_restrict_graphSubmodule_sub_one [Finite K] [FiniteDimensional K V]
    {B : BilinForm K V} (hB : B.IsAlt) (hnd : B.Nondegenerate) {e e' : ℕ}
    {U : Submodule K V} (hU : U ∈ B.symplecticNondegenerateSubspaces e)
    (hd : Module.finrank K V = e + e') :
    ∑ᶠ A : B.orthogonal U →ₗ[K] U,
        (Nat.card (LinearMap.ker (B.restrict (graphSubmodule U (B.orthogonal U) A))) - 1) =
      (Nat.card K ^ e' - 1) * (Nat.card K ^ e - 1) * Nat.card K ^ ((e - 1) * (e' - 1)) := by
  classical
  -- Step 1: Establish nondegeneracy and dimensions of `U` and `W := B.orthogonal U`.
  let W := B.orthogonal U
  have hU_nd : (B.restrict U).Nondegenerate :=
    restrict_nondegenerate_of_mem_symplecticNondegenerateSubspaces hU
  have hW_nd : (B.restrict W).Nondegenerate :=
    restrict_nondegenerate_orthogonal_of_mem_symplecticNondegenerateSubspaces hB.isRefl hnd hU
  have hcompl : IsCompl U W :=
    isCompl_orthogonal_of_mem_symplecticNondegenerateSubspaces hB.isRefl hU
  have hU_dim : Module.finrank K U = e := finrank_of_mem_symplecticNondegenerateSubspaces hU
  have hW_dim : Module.finrank K W = e' := by
    rw [finrank_orthogonal_of_mem_symplecticNondegenerateSubspaces hnd hU, hd]
    omega
  -- Step 2: Equivalence between the incidence set `S` and the two fiber decompositions.
  let P (A : W →ₗ[K] U) (x : {w : W // w ≠ 0}) : Prop :=
    (⟨(x.1 : V) + (A x.1 : V), mem_graphSubmodule_of_mem A x.1⟩ : graphSubmodule U W A) ∈
      LinearMap.ker (B.restrict (graphSubmodule U W A))
  let S := {p : (W →ₗ[K] U) × {w : W // w ≠ 0} // P p.1 p.2}
  let eLHS : S ≃
      Σ A : W →ₗ[K] U, {r : LinearMap.ker (B.restrict (graphSubmodule U W A)) // r ≠ 0} :=
    { toFun := fun ⟨⟨A, x⟩, hx⟩ ↦
        ⟨A, ⟨⟨⟨(x.1 : V) + (A x.1 : V), mem_graphSubmodule_of_mem A x.1⟩, hx⟩, fun h0 ↦ by
          have hval : (x.1 : V) + (A x.1 : V) = 0 := congrArg (fun z ↦ (z.1 : V)) h0
          have hinj := graphMap_injective hcompl.disjoint A
          have hx0 : x.1 = 0 := hinj (by simpa using hval)
          exact x.2 hx0⟩⟩
      invFun := fun ⟨A, r⟩ ↦
        let w : W := Classical.choose (mem_graphSubmodule_iff.mp r.1.1.2)
        have hw : (w : V) + (A w : V) = (r.1.1 : V) :=
          Classical.choose_spec (mem_graphSubmodule_iff.mp r.1.1.2)
        have hw_ne : w ≠ 0 := fun h0 ↦ by
          apply r.2
          apply Subtype.ext
          apply Subtype.ext
          rw [← hw, h0]
          simp
        ⟨⟨A, ⟨w, hw_ne⟩⟩, by
          have hr_eq : (⟨(w : V) + (A w : V), mem_graphSubmodule_of_mem A w⟩ :
              graphSubmodule U W A) = r.1.1 := Subtype.ext hw
          change (⟨(w : V) + (A w : V), mem_graphSubmodule_of_mem A w⟩ :
              graphSubmodule U W A) ∈ LinearMap.ker (B.restrict (graphSubmodule U W A))
          rw [hr_eq]
          exact r.1.2⟩
      left_inv := fun ⟨⟨A, x⟩, hx⟩ ↦ by
        apply Subtype.ext
        refine Prod.ext rfl ?_
        apply Subtype.ext
        have hinj := graphMap_injective hcompl.disjoint A
        apply hinj
        exact Classical.choose_spec (mem_graphSubmodule_iff.mp (mem_graphSubmodule_of_mem A x.1))
      right_inv := fun ⟨A, r⟩ ↦ by
        refine Sigma.ext rfl (heq_of_eq ?_)
        apply Subtype.ext
        apply Subtype.ext
        apply Subtype.ext
        exact Classical.choose_spec (mem_graphSubmodule_iff.mp r.1.1.2) }
  let eRHS : S ≃ Σ (x : {w : W // w ≠ 0}) (u : {v : U // v ≠ 0}),
      {A : W →ₗ[K] U // A x.1 = u.1 ∧ ∀ y : W, B (x.1 : V) (y : V) + B (u.1 : V) (A y : V) = 0} :=
    { toFun := fun ⟨⟨A, x⟩, hx⟩ ↦
        have horth : ∀ y : W, B (x.1 : V) (y : V) + B (A x.1 : V) (A y : V) = 0 :=
          (mem_ker_restrict_graphSubmodule_iff hB.isRefl A x.1).mp hx
        have hAx_ne : A x.1 ≠ 0 := by
          intro h0
          apply x.2
          refine hW_nd.1 x.1 fun y ↦ ?_
          have hy := horth y
          simpa [h0] using hy
        ⟨x, ⟨A x.1, hAx_ne⟩, ⟨A, rfl, horth⟩⟩
      invFun := fun ⟨x, u, A⟩ ↦
        ⟨⟨A.1, x⟩, (mem_ker_restrict_graphSubmodule_iff hB.isRefl A.1 x.1).mpr (fun y ↦ by
          simpa [A.2.1] using A.2.2 y)⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨x, ⟨u, hu⟩, ⟨A, hAx, hAorth⟩⟩ ↦ by
        cases hAx
        rfl }
  -- Step 3: Evaluate `Nat.card S` along both projections.
  have _ : Finite K := inferInstance
  have _ : Finite U := Module.finite_of_finite K
  have _ : Finite W := Module.finite_of_finite K
  have _ : Finite (W →ₗ[K] U) := Module.finite_of_finite K
  let _ : Fintype (W →ₗ[K] U) := Fintype.ofFinite _
  let _ : Fintype {w : W // w ≠ 0} := Fintype.ofFinite _
  let _ : Fintype {v : U // v ≠ 0} := Fintype.ofFinite _
  have _ : ∀ A : W →ₗ[K] U,
      Finite {r : LinearMap.ker (B.restrict (graphSubmodule U W A)) // r ≠ 0} := fun A ↦
    let _ : Finite (LinearMap.ker (B.restrict (graphSubmodule U W A))) :=
      Module.finite_of_finite K
    Subtype.finite
  have _ : ∀ (x : {w : W // w ≠ 0}) (u : {v : U // v ≠ 0}),
      Finite {A : W →ₗ[K] U //
        A x.1 = u.1 ∧ ∀ y : W, B (x.1 : V) (y : V) + B (u.1 : V) (A y : V) = 0} :=
    fun _ _ ↦ inferInstance
  have _ : ∀ x : {w : W // w ≠ 0},
      Finite (Σ u : {v : U // v ≠ 0},
        {A : W →ₗ[K] U //
          A x.1 = u.1 ∧ ∀ y : W, B (x.1 : V) (y : V) + B (u.1 : V) (A y : V) = 0}) :=
    fun _ ↦ inferInstance
  have hLHS : Nat.card S =
      ∑ᶠ A : W →ₗ[K] U, (Nat.card (LinearMap.ker (B.restrict (graphSubmodule U W A))) - 1) := by
    rw [finsum_eq_sum_of_fintype, Nat.card_congr eLHS, Nat.card_sigma]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    have _ : Finite (LinearMap.ker (B.restrict (graphSubmodule U W A))) :=
      Module.finite_of_finite K
    exact natCard_ne_zero _
  have hRHS : Nat.card S =
      (Nat.card K ^ e' - 1) * (Nat.card K ^ e - 1) * Nat.card K ^ ((e - 1) * (e' - 1)) := by
    rw [Nat.card_congr eRHS, Nat.card_sigma]
    have hinner (x : {w : W // w ≠ 0}) :
        Nat.card (Σ u : {v : U // v ≠ 0},
          {A : W →ₗ[K] U // A x.1 = u.1 ∧
            ∀ y : W, B (x.1 : V) (y : V) + B (u.1 : V) (A y : V) = 0}) =
          (Nat.card K ^ e - 1) * Nat.card K ^ ((e - 1) * (e' - 1)) := by
      rw [Nat.card_sigma]
      have hfib (u : {v : U // v ≠ 0}) :
          Nat.card {A : W →ₗ[K] U // A x.1 = u.1 ∧
            ∀ y : W, B (x.1 : V) (y : V) + B (u.1 : V) (A y : V) = 0} =
            Nat.card K ^ ((e - 1) * (e' - 1)) := by
        rw [natCard_linearMap_apply_eq_and_orth_eq hB hU_nd x.2 u.2, hU_dim, hW_dim]
      simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        ← Nat.card_eq_fintype_card]
      have hU_ne : Nat.card {v : U // v ≠ 0} = Nat.card K ^ e - 1 := by
        rw [natCard_ne_zero U, Module.natCard_eq_pow_finrank (K := K) (V := U), hU_dim]
      rw [hU_ne]
    simp only [hinner, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card]
    have hW_ne : Nat.card {w : W // w ≠ 0} = Nat.card K ^ e' - 1 := by
      rw [natCard_ne_zero W, Module.natCard_eq_pow_finrank (K := K) (V := W), hW_dim]
    rw [hW_ne, mul_assoc]
  exact hLHS.symm.trans hRHS

end FiberDoubleCount

/-! ### 4. Direct-sum proportion bounds -/

section ProportionBounds

/-- Elementary real inequality used in the symplectic direct-sum proportion bound:
for every real `q ≥ 2`, `1 - 5 / (3 * q) < (1 - q / (q ^ 2 - 1)) * (1 - q⁻¹ ^ 2 - q⁻¹ ^ 4)`. -/
theorem real_symplectic_directSum_ineq {q : ℝ} (hq : 2 ≤ q) :
    1 - 5 / (3 * q) < (1 - q / (q ^ 2 - 1)) * (1 - q⁻¹ ^ 2 - q⁻¹ ^ 4) := by
  have hq0 : q ≠ 0 := by linarith
  have hq2m1 : 0 < q ^ 2 - 1 := by nlinarith
  have hden : 0 < 3 * q ^ 5 * (q ^ 2 - 1) := by positivity
  rw [← sub_pos]
  have hdiff : (1 - q / (q ^ 2 - 1)) * (1 - q⁻¹ ^ 2 - q⁻¹ ^ 4) - (1 - 5 / (3 * q)) =
      (q ^ 4 * (2 * q + 1) * (q - 2) + 3 * q ^ 2 + 3 * q) / (3 * q ^ 5 * (q ^ 2 - 1)) := by
    field_simp [hq0, hq2m1.ne']
    ring
  rw [hdiff]
  have hnum : 0 < q ^ 4 * (2 * q + 1) * (q - 2) + 3 * q ^ 2 + 3 * q := by
    have h1 : 0 ≤ q ^ 4 * (2 * q + 1) * (q - 2) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hq)
    have h2 : 0 < 3 * q ^ 2 + 3 * q := by positivity
    rw [add_assoc]
    exact add_pos_of_nonneg_of_pos h1 h2
  exact div_pos hnum hden

private lemma nondegenerate_restrict_top {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B : BilinForm K V} (hnd : B.Nondegenerate) :
    (B.restrict (⊤ : Submodule K V)).Nondegenerate :=
  ⟨fun x hx ↦ Subtype.ext (hnd.1 x.1 fun v ↦ hx ⟨v, trivial⟩),
    fun x hx ↦ Subtype.ext (hnd.2 x.1 fun v ↦ hx ⟨v, trivial⟩)⟩

/-- For a fixed nondegenerate `e`-subspace `U`, the number of nondegenerate `e'`-subspaces `U'`
such that `U ⊓ U' = ⊥` and `B|_{U ⊔ U'}` is nondegenerate strictly exceeds
`q ^ (e * e') * (1 - q / (q ^ 2 - 1))`. -/
theorem symplectic_nondegenerate_complement_natCard_gt {K V : Type*} [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {B : BilinForm K V} (hB : B.IsAlt) (hnd : B.Nondegenerate) {e e' : ℕ}
    (he' : Even e') (he2 : 2 ≤ e) (he'2 : 2 ≤ e')
    (hd : Module.finrank K V = e + e') (U : B.symplecticNondegenerateSubspaces e) :
    (Nat.card K : ℝ) ^ (e * e') * (1 - (Nat.card K : ℝ) / ((Nat.card K : ℝ) ^ 2 - 1)) <
      (Nat.card {U' : B.symplecticNondegenerateSubspaces e' //
        U.1 ⊓ U'.1 = ⊥ ∧ (B.restrict (U.1 ⊔ U'.1)).Nondegenerate} : ℝ) := by
  classical
  -- Step 1: Identify nondegenerate complements `U'` with nondegenerate graph maps `A : W →ₗ[K]
  -- U.1`.
  let W := B.orthogonal U.1
  have hcompl : IsCompl U.1 W :=
    isCompl_orthogonal_of_mem_symplecticNondegenerateSubspaces hB.isRefl U.2
  have hU_dim : Module.finrank K U.1 = e := finrank_of_mem_symplecticNondegenerateSubspaces U.2
  have hW_dim : Module.finrank K W = e' := by
    rw [finrank_orthogonal_of_mem_symplecticNondegenerateSubspaces hnd U.2, hd]
    omega
  let eGood :
      {A : W →ₗ[K] U.1 // (B.restrict (graphSubmodule U.1 W A)).Nondegenerate} ≃
      {U' : B.symplecticNondegenerateSubspaces e' //
        U.1 ⊓ U'.1 = ⊥ ∧ (B.restrict (U.1 ⊔ U'.1)).Nondegenerate} :=
    { toFun := fun A ↦
        ⟨⟨graphSubmodule U.1 W A.1, mem_symplecticNondegenerateSubspaces_iff.mpr
            ⟨by rw [finrank_graphSubmodule hcompl.disjoint A.1, hW_dim], A.2⟩⟩,
          inf_graphSubmodule_eq_bot hcompl.disjoint A.1, by
          rw [sup_graphSubmodule_eq_top hcompl.sup_eq_top A.1]
          exact nondegenerate_restrict_top hnd⟩
      invFun := fun U' ↦
        let A := (graphSubmoduleEquivComplement hcompl).symm
          ⟨U'.1.1, by rw [hW_dim]; exact finrank_of_mem_symplecticNondegenerateSubspaces U'.1.2,
            U'.2.1⟩
        ⟨A, by
          have hEq := congrArg Subtype.val
            ((graphSubmoduleEquivComplement hcompl).apply_symm_apply
              ⟨U'.1.1, by
                  rw [hW_dim]
                  exact finrank_of_mem_symplecticNondegenerateSubspaces U'.1.2,
                U'.2.1⟩)
          rw [coe_graphSubmoduleEquivComplement_apply] at hEq
          change graphSubmodule U.1 W A = U'.1.1 at hEq
          rw [hEq]
          exact restrict_nondegenerate_of_mem_symplecticNondegenerateSubspaces U'.1.2⟩
      left_inv := fun A ↦ by
        apply Subtype.ext
        exact (graphSubmoduleEquivComplement hcompl).symm_apply_apply A.1
      right_inv := fun U' ↦ by
        apply Subtype.ext
        apply Subtype.ext
        have hEq := congrArg Subtype.val
          ((graphSubmoduleEquivComplement hcompl).apply_symm_apply
            ⟨U'.1.1, by
                rw [hW_dim]
                exact finrank_of_mem_symplecticNondegenerateSubspaces U'.1.2,
              U'.2.1⟩)
        rw [coe_graphSubmoduleEquivComplement_apply] at hEq
        exact hEq }
  -- Step 2: Bound `N_bad * (q^2 - 1)` by the double-counted radical sum.
  have _ : Finite K := inferInstance
  have _ : Finite U.1 := Module.finite_of_finite K
  have _ : Finite W := Module.finite_of_finite K
  have _ : Finite (W →ₗ[K] U.1) := Module.finite_of_finite K
  let _ : Fintype (W →ₗ[K] U.1) := Fintype.ofFinite _
  let q : ℕ := Nat.card K
  have hq2 : 2 ≤ q := Finite.one_lt_card
  have hBadBound :
      Nat.card {A : W →ₗ[K] U.1 // ¬ (B.restrict (graphSubmodule U.1 W A)).Nondegenerate} *
        (q ^ 2 - 1) ≤
      ∑ A : W →ₗ[K] U.1,
        (Nat.card (LinearMap.ker (B.restrict (graphSubmodule U.1 W A))) - 1) := by
    have hstep : ∀ A : W →ₗ[K] U.1,
        (if ¬ (B.restrict (graphSubmodule U.1 W A)).Nondegenerate then q ^ 2 - 1 else 0) ≤
          Nat.card (LinearMap.ker (B.restrict (graphSubmodule U.1 W A))) - 1 := by
      intro A
      by_cases hdeg : (B.restrict (graphSubmodule U.1 W A)).Nondegenerate
      · simp [hdeg]
      · simp only [hdeg, not_false_eq_true, ↓reduceIte]
        have hdimG : Even (Module.finrank K (graphSubmodule U.1 W A)) := by
          rw [finrank_graphSubmodule hcompl.disjoint A, hW_dim]
          exact he'
        have hker := sq_sub_one_le_natCard_nonzero_ker_of_not_nondegenerate hB hdimG hdeg
        have _ : Finite (LinearMap.ker (B.restrict (graphSubmodule U.1 W A))) :=
          Module.finite_of_finite K
        rw [natCard_ne_zero] at hker
        dsimp only [q]
        exact hker
    have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun A _ ↦ hstep A
    have hsum_if :
        (∑ A : W →ₗ[K] U.1,
          if ¬ (B.restrict (graphSubmodule U.1 W A)).Nondegenerate then q ^ 2 - 1 else 0) =
        Nat.card {A : W →ₗ[K] U.1 // ¬ (B.restrict (graphSubmodule U.1 W A)).Nondegenerate} *
          (q ^ 2 - 1) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
        ← Fintype.card_subtype, Nat.card_eq_fintype_card]
    linarith [hsum_le, hsum_if]
  have hDouble :
      ∑ A : W →ₗ[K] U.1,
          (Nat.card (LinearMap.ker (B.restrict (graphSubmodule U.1 W A))) - 1) =
        (Nat.card K ^ e' - 1) * (Nat.card K ^ e - 1) *
          Nat.card K ^ ((e - 1) * (e' - 1)) := by
    rw [← finsum_eq_sum_of_fintype]
    exact sum_natCard_ker_restrict_graphSubmodule_sub_one hB hnd U.2 hd
  -- Step 3: Deduce `N_bad < q^(e * e') * q / (q^2 - 1)` and subtract from `q^(e * e')`.
  have hStrict : (q ^ e' - 1) * (q ^ e - 1) * q ^ ((e - 1) * (e' - 1)) < q ^ (e * e' + 1) := by
    have hq_pos : 0 < q := by omega
    have hqe' : 1 ≤ q ^ e' := Nat.one_le_pow _ _ hq_pos
    have hqe : 1 ≤ q ^ e := Nat.one_le_pow _ _ hq_pos
    have hpow_ne : 0 < q ^ ((e - 1) * (e' - 1)) := pow_pos hq_pos _
    have h1 : (q ^ e' - 1) * (q ^ e - 1) < q ^ e' * q ^ e := by
      zify [hqe', hqe]
      have hqe'_pos : (1 : ℤ) ≤ (q : ℤ) ^ e' := by exact_mod_cast hqe'
      have hqe_pos : (1 : ℤ) ≤ (q : ℤ) ^ e := by exact_mod_cast hqe
      nlinarith [hqe'_pos, hqe_pos]
    have h2 : (q ^ e' - 1) * (q ^ e - 1) * q ^ ((e - 1) * (e' - 1)) <
        q ^ e' * q ^ e * q ^ ((e - 1) * (e' - 1)) :=
      Nat.mul_lt_mul_of_pos_right h1 hpow_ne
    have hexp : e' + e + (e - 1) * (e' - 1) = e * e' + 1 := by
      zify [show 1 ≤ e by omega, show 1 ≤ e' by omega]
      ring
    calc
      (q ^ e' - 1) * (q ^ e - 1) * q ^ ((e - 1) * (e' - 1))
          < q ^ e' * q ^ e * q ^ ((e - 1) * (e' - 1)) := h2
      _ = q ^ (e' + e + (e - 1) * (e' - 1)) := by rw [← pow_add, ← pow_add]
      _ = q ^ (e * e' + 1) := by rw [hexp]
  have hBadLt :
      Nat.card {A : W →ₗ[K] U.1 // ¬ (B.restrict (graphSubmodule U.1 W A)).Nondegenerate} *
        (q ^ 2 - 1) < q ^ (e * e' + 1) := by
    calc
      Nat.card {A : W →ₗ[K] U.1 // ¬ (B.restrict (graphSubmodule U.1 W A)).Nondegenerate} *
          (q ^ 2 - 1)
          ≤ ∑ A : W →ₗ[K] U.1,
              (Nat.card (LinearMap.ker (B.restrict (graphSubmodule U.1 W A))) - 1) := hBadBound
      _ = (q ^ e' - 1) * (q ^ e - 1) * q ^ ((e - 1) * (e' - 1)) := hDouble
      _ < q ^ (e * e' + 1) := hStrict
  have hSplit :
      Nat.card {A : W →ₗ[K] U.1 // (B.restrict (graphSubmodule U.1 W A)).Nondegenerate} +
        Nat.card {A : W →ₗ[K] U.1 // ¬ (B.restrict (graphSubmodule U.1 W A)).Nondegenerate} =
      q ^ (e * e') := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Fintype.card_subtype, Finset.card_filter_add_card_filter_not, Finset.card_univ,
      ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := K),
      Module.finrank_linearMap, hU_dim, hW_dim, mul_comm]
  have hBadLtR :
      (Nat.card {A : W →ₗ[K] U.1 // ¬ (B.restrict (graphSubmodule U.1 W A)).Nondegenerate} : ℝ) *
        ((q : ℝ) ^ 2 - 1) < (q : ℝ) ^ (e * e' + 1) := by
    have hBadLtR_nat :
        ((Nat.card {A : W →ₗ[K] U.1 // ¬ (B.restrict (graphSubmodule U.1 W A)).Nondegenerate} *
          (q ^ 2 - 1) : ℕ) : ℝ) < ((q ^ (e * e' + 1) : ℕ) : ℝ) := by
      exact_mod_cast hBadLt
    rw [Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow 2 q (by omega)), Nat.cast_pow, Nat.cast_one,
      Nat.cast_pow] at hBadLtR_nat
    exact hBadLtR_nat
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hq2m1_pos : (0 : ℝ) < (q : ℝ) ^ 2 - 1 := by nlinarith
  have hBadDiv :
      (Nat.card {A : W →ₗ[K] U.1 //
          ¬ (B.restrict (graphSubmodule U.1 W A)).Nondegenerate} : ℝ) <
        (q : ℝ) ^ (e * e') * ((q : ℝ) / ((q : ℝ) ^ 2 - 1)) := by
    have hBadLtR' :
        (Nat.card {A : W →ₗ[K] U.1 //
            ¬ (B.restrict (graphSubmodule U.1 W A)).Nondegenerate} : ℝ) *
          ((q : ℝ) ^ 2 - 1) < (q : ℝ) ^ (e * e') * (q : ℝ) := by
      rw [← pow_succ]
      exact hBadLtR
    have hdiv := (lt_div_iff₀ hq2m1_pos).mpr hBadLtR'
    rwa [mul_div_assoc] at hdiv
  have hSplitR :
      (Nat.card {A : W →ₗ[K] U.1 // (B.restrict (graphSubmodule U.1 W A)).Nondegenerate} : ℝ) +
        (Nat.card {A : W →ₗ[K] U.1 //
            ¬ (B.restrict (graphSubmodule U.1 W A)).Nondegenerate} : ℝ) =
      (q : ℝ) ^ (e * e') := by
    exact_mod_cast hSplit
  rw [← Nat.card_congr eGood]
  have hGoodR :
      (Nat.card {A : W →ₗ[K] U.1 // (B.restrict (graphSubmodule U.1 W A)).Nondegenerate} : ℝ) =
        (q : ℝ) ^ (e * e') -
          (Nat.card {A : W →ₗ[K] U.1 //
              ¬ (B.restrict (graphSubmodule U.1 W A)).Nondegenerate} : ℝ) :=
    eq_sub_of_add_eq hSplitR
  rw [hGoodR]
  dsimp only [q]
  linarith [hBadDiv]

/-- For any fixed `U ∈ B.symplecticNondegenerateSubspaces e`, the proportion of
`U' ∈ B.symplecticNondegenerateSubspaces e'` satisfying `U ⊓ U' = ⊥` and
`(B.restrict (U ⊔ U')).Nondegenerate` strictly exceeds `1 - 5 / (3 * q)`. -/
theorem symplectic_complement_proportion_gt {K V : Type*} [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {B : BilinForm K V} (hB : B.IsAlt) (hnd : B.Nondegenerate) {e e' : ℕ}
    (he' : Even e') (he2 : 2 ≤ e) (he'2 : 2 ≤ e')
    (hd : Module.finrank K V = e + e') (U : B.symplecticNondegenerateSubspaces e) :
    1 - 5 / (3 * (Nat.card K : ℝ)) <
      (Nat.card {U' : B.symplecticNondegenerateSubspaces e' //
          U.1 ⊓ U'.1 = ⊥ ∧ (B.restrict (U.1 ⊔ U'.1)).Nondegenerate} : ℝ) /
        (Nat.card (B.symplecticNondegenerateSubspaces e') : ℝ) := by
  have hq_nat : 2 ≤ Nat.card K := Finite.one_lt_card
  have hq : (2 : ℝ) ≤ (Nat.card K : ℝ) := by exact_mod_cast hq_nat
  have hq2_gt1 : (1 : ℝ) < (Nat.card K : ℝ) ^ 2 := by nlinarith
  have hq4_cond : (0 : ℝ) < ((Nat.card K : ℝ) ^ 2) ^ 2 - (Nat.card K : ℝ) ^ 2 - 1 := by
    nlinarith
  have hGood := symplectic_nondegenerate_complement_natCard_gt hB hnd he' he2 he'2 hd U
  have hSub := natCard_symplecticNondegenerateSubspaces hB hnd he' (e := e') (by omega)
  rw [hd, show e + e' - e' = e by omega, mul_comm e' e] at hSub
  have hqBinom :
      QCalculus.qBinomRatio ((Nat.card K : ℝ) ^ 2) ((e + e') / 2) (e' / 2) <
        (1 - ((Nat.card K : ℝ) ^ 2)⁻¹ - ((Nat.card K : ℝ) ^ 2)⁻¹ ^ 2)⁻¹ := by
    have hle_mid :=
      QCalculus.qBinomRatio_le_mid hq2_gt1 (n := (e + e') / 2) (k := e' / 2) (by omega)
    have hmid_lt := QCalculus.qBinomRatio_mid_lt_inv_omegaInf hq2_gt1 ((e + e') / 2)
    have hinf_lt := QCalculus.inv_omegaInf_lt_inv_one_sub hq2_gt1 hq4_cond
    linarith
  have hDenPos : (0 : ℝ) < (Nat.card (B.symplecticNondegenerateSubspaces e') : ℝ) := by
    rw [hSub]
    have hpow_pos : (0 : ℝ) < (Nat.card K : ℝ) ^ (e * e') := by positivity
    have hqb_pos :
        (0 : ℝ) < QCalculus.qBinomRatio ((Nat.card K : ℝ) ^ 2) ((e + e') / 2) (e' / 2) :=
      QCalculus.qBinomRatio_pos (by nlinarith [le_abs_self ((Nat.card K : ℝ) ^ 2)]) _ _
    exact mul_pos hpow_pos hqb_pos
  have hFactorPos : (0 : ℝ) < 1 - ((Nat.card K : ℝ) ^ 2)⁻¹ - ((Nat.card K : ℝ) ^ 2)⁻¹ ^ 2 := by
    have hq0 : (Nat.card K : ℝ) ≠ 0 := by linarith
    rw [show 1 - ((Nat.card K : ℝ) ^ 2)⁻¹ - ((Nat.card K : ℝ) ^ 2)⁻¹ ^ 2 =
        (((Nat.card K : ℝ) ^ 2) ^ 2 - (Nat.card K : ℝ) ^ 2 - 1) / ((Nat.card K : ℝ) ^ 2) ^ 2 by
      field_simp [hq0]]
    positivity
  have hSubLt :
      (Nat.card (B.symplecticNondegenerateSubspaces e') : ℝ) <
        (Nat.card K : ℝ) ^ (e * e') /
          (1 - ((Nat.card K : ℝ) ^ 2)⁻¹ - ((Nat.card K : ℝ) ^ 2)⁻¹ ^ 2) := by
    rw [hSub, div_eq_mul_inv]
    exact mul_lt_mul_of_pos_left hqBinom (by positivity)
  have hLeftPos : (0 : ℝ) < 1 - (Nat.card K : ℝ) / ((Nat.card K : ℝ) ^ 2 - 1) := by
    have hq2m1 : (0 : ℝ) < (Nat.card K : ℝ) ^ 2 - 1 := by nlinarith
    rw [sub_pos, div_lt_one hq2m1]
    nlinarith
  have hRightNonneg : 0 ≤ (Nat.card K : ℝ) ^ (e * e') *
      (1 - (Nat.card K : ℝ) / ((Nat.card K : ℝ) ^ 2 - 1)) := by
    exact mul_nonneg (by positivity) hLeftPos.le
  have hInvLt :
      (1 - ((Nat.card K : ℝ) ^ 2)⁻¹ - ((Nat.card K : ℝ) ^ 2)⁻¹ ^ 2) /
          (Nat.card K : ℝ) ^ (e * e') <
        ((Nat.card (B.symplecticNondegenerateSubspaces e') : ℝ))⁻¹ := by
    have hdiv := inv_strictAnti₀ hDenPos hSubLt
    rwa [inv_div] at hdiv
  have hProdLt :
      (1 - (Nat.card K : ℝ) / ((Nat.card K : ℝ) ^ 2 - 1)) *
          (1 - (Nat.card K : ℝ)⁻¹ ^ 2 - (Nat.card K : ℝ)⁻¹ ^ 4) <
        (Nat.card {U' : B.symplecticNondegenerateSubspaces e' //
            U.1 ⊓ U'.1 = ⊥ ∧ (B.restrict (U.1 ⊔ U'.1)).Nondegenerate} : ℝ) /
          (Nat.card (B.symplecticNondegenerateSubspaces e') : ℝ) := by
    have hpow0 : (Nat.card K : ℝ) ^ (e * e') ≠ 0 := by positivity
    have hinv_eq :
        ((Nat.card K : ℝ) ^ 2)⁻¹ = (Nat.card K : ℝ)⁻¹ ^ 2 ∧
          ((Nat.card K : ℝ) ^ 2)⁻¹ ^ 2 = (Nat.card K : ℝ)⁻¹ ^ 4 := by
      refine ⟨(inv_pow _ 2).symm, ?_⟩
      rw [← inv_pow, ← pow_mul]
    have hLHS_eq :
        (1 - (Nat.card K : ℝ) / ((Nat.card K : ℝ) ^ 2 - 1)) *
            (1 - (Nat.card K : ℝ)⁻¹ ^ 2 - (Nat.card K : ℝ)⁻¹ ^ 4) =
          ((Nat.card K : ℝ) ^ (e * e') *
              (1 - (Nat.card K : ℝ) / ((Nat.card K : ℝ) ^ 2 - 1))) *
            ((1 - ((Nat.card K : ℝ) ^ 2)⁻¹ - ((Nat.card K : ℝ) ^ 2)⁻¹ ^ 2) /
              (Nat.card K : ℝ) ^ (e * e')) := by
      rw [hinv_eq.2, hinv_eq.1]
      field_simp [hpow0]
    rw [hLHS_eq, div_eq_mul_inv]
    exact mul_lt_mul'' hGood hInvLt hRightNonneg (div_nonneg hFactorPos.le (by positivity))
  exact (real_symplectic_directSum_ineq hq).trans hProdLt

/-- **Symplectic direct-sum proportion** (Glasby–Ihringer–Mattheus 2023):
In a finite-dimensional nondegenerate alternating space `(V, B)` of dimension `e + e'` over a
finite field `K` of cardinality `q` (`e, e' ≥ 2` even), the proportion of pairs
`(U, U') ∈ S_e(V) × S_{e'}(V)` satisfying `U ⊓ U' = ⊥` and `B|_{U ⊔ U'}` nondegenerate strictly
exceeds `1 - 5 / (3 * q)`. -/
theorem symplectic_directSum_proportion_ge {K V : Type*} [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {B : BilinForm K V} (hB : B.IsAlt) (hnd : B.Nondegenerate) {e e' : ℕ}
    (he : Even e) (he' : Even e') (he2 : 2 ≤ e) (he'2 : 2 ≤ e')
    (hd : Module.finrank K V = e + e') :
    1 - 5 / (3 * (Nat.card K : ℝ)) <
      (Nat.card {p : B.symplecticNondegenerateSubspaces e ×
            B.symplecticNondegenerateSubspaces e' //
          p.1.1 ⊓ p.2.1 = ⊥ ∧ (B.restrict (p.1.1 ⊔ p.2.1)).Nondegenerate} : ℝ) /
        ((Nat.card (B.symplecticNondegenerateSubspaces e) : ℝ) *
          (Nat.card (B.symplecticNondegenerateSubspaces e') : ℝ)) := by
  classical
  -- Step 1: Fix a basepoint `U₀'` and transport good complements along Witt isometries.
  obtain ⟨U₀, hU₀⟩ := exists_mem_symplecticNondegenerateSubspaces hB hnd he (by omega)
  let U₀' : B.symplecticNondegenerateSubspaces e := ⟨U₀, hU₀⟩
  let Good (U : B.symplecticNondegenerateSubspaces e) : Type _ :=
    {U' : B.symplecticNondegenerateSubspaces e' //
      U.1 ⊓ U'.1 = ⊥ ∧ (B.restrict (U.1 ⊔ U'.1)).Nondegenerate}
  have hEquivGood (U : B.symplecticNondegenerateSubspaces e) : Nonempty (Good U₀' ≃ Good U) := by
    obtain ⟨g, hg, hmap⟩ := exists_isometryGroup_map_eq hB hnd U₀'.2 U.2
    have hginv : g⁻¹ ∈ B.isometryGroup := B.isometryGroup.inv_mem hg
    have hid_left : ((g⁻¹ : V ≃ₗ[K] V) : V →ₗ[K] V).comp (g : V →ₗ[K] V) = LinearMap.id := by
      ext z; simp
    have hid_right : (g : V →ₗ[K] V).comp ((g⁻¹ : V ≃ₗ[K] V) : V →ₗ[K] V) = LinearMap.id := by
      ext z; simp
    have hmap_inv : U.1.map ((g⁻¹ : V ≃ₗ[K] V) : V →ₗ[K] V) = U₀'.1 := by
      have h := congrArg (Submodule.map ((g⁻¹ : V ≃ₗ[K] V) : V →ₗ[K] V)) hmap
      rw [← Submodule.map_comp, hid_left, Submodule.map_id] at h
      exact h.symm
    refine ⟨{
      toFun := fun U' ↦
        ⟨⟨U'.1.1.map (g : V →ₗ[K] V),
            map_mem_symplecticNondegenerateSubspaces_of_mem_isometryGroup hg U'.1.2⟩,
          by
            rw [← hmap, ← Submodule.map_inf _ g.injective, U'.2.1, Submodule.map_bot],
          by
            rw [← hmap, ← Submodule.map_sup]
            let d := Module.finrank K ↥(U₀'.1 ⊔ U'.1.1)
            have hmem : U₀'.1 ⊔ U'.1.1 ∈ B.symplecticNondegenerateSubspaces d :=
              mem_symplecticNondegenerateSubspaces_iff.mpr ⟨rfl, U'.2.2⟩
            exact restrict_nondegenerate_of_mem_symplecticNondegenerateSubspaces
              (map_mem_symplecticNondegenerateSubspaces_of_mem_isometryGroup hg hmem)⟩
      invFun := fun U' ↦
        ⟨⟨U'.1.1.map ((g⁻¹ : V ≃ₗ[K] V) : V →ₗ[K] V),
            map_mem_symplecticNondegenerateSubspaces_of_mem_isometryGroup hginv U'.1.2⟩,
          by
            rw [← hmap_inv, ← Submodule.map_inf _ g⁻¹.injective, U'.2.1, Submodule.map_bot],
          by
            rw [← hmap_inv, ← Submodule.map_sup]
            let d := Module.finrank K ↥(U.1 ⊔ U'.1.1)
            have hmem : U.1 ⊔ U'.1.1 ∈ B.symplecticNondegenerateSubspaces d :=
              mem_symplecticNondegenerateSubspaces_iff.mpr ⟨rfl, U'.2.2⟩
            exact restrict_nondegenerate_of_mem_symplecticNondegenerateSubspaces
              (map_mem_symplecticNondegenerateSubspaces_of_mem_isometryGroup hginv hmem)⟩
      left_inv := fun U' ↦ by
        apply Subtype.ext
        apply Subtype.ext
        dsimp only
        rw [← Submodule.map_comp, hid_left, Submodule.map_id]
      right_inv := fun U' ↦ by
        apply Subtype.ext
        apply Subtype.ext
        dsimp only
        rw [← Submodule.map_comp, hid_right, Submodule.map_id] }⟩
  -- Step 2: Factor the pair count over `U₀'` and apply `symplectic_complement_proportion_gt`.
  have _ : Finite K := inferInstance
  have _ : Finite V := Module.finite_of_finite K
  have _ : Finite (Submodule K V) := inferInstance
  have _ : Finite (B.symplecticNondegenerateSubspaces e) := inferInstance
  let _ : Fintype (B.symplecticNondegenerateSubspaces e) := Fintype.ofFinite _
  let eFib :
      {p : B.symplecticNondegenerateSubspaces e × B.symplecticNondegenerateSubspaces e' //
          p.1.1 ⊓ p.2.1 = ⊥ ∧ (B.restrict (p.1.1 ⊔ p.2.1)).Nondegenerate} ≃
        Σ U : B.symplecticNondegenerateSubspaces e, Good U :=
    { toFun := fun p ↦ ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
      invFun := fun ⟨U, U'⟩ ↦ ⟨(U, U'.1), U'.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hCardPair :
      Nat.card {p : B.symplecticNondegenerateSubspaces e ×
            B.symplecticNondegenerateSubspaces e' //
          p.1.1 ⊓ p.2.1 = ⊥ ∧ (B.restrict (p.1.1 ⊔ p.2.1)).Nondegenerate} =
        Nat.card (B.symplecticNondegenerateSubspaces e) * Nat.card (Good U₀') := by
    rw [Nat.card_congr eFib, Nat.card_sigma]
    have hconst (U : B.symplecticNondegenerateSubspaces e) :
        Nat.card (Good U) = Nat.card (Good U₀') := by
      obtain ⟨φ⟩ := hEquivGood U
      exact (Nat.card_congr φ).symm
    simp only [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card]
  have hSe_pos : (0 : ℝ) < (Nat.card (B.symplecticNondegenerateSubspaces e) : ℝ) := by
    have : Nonempty (B.symplecticNondegenerateSubspaces e) := ⟨U₀'⟩
    exact_mod_cast Nat.card_pos (α := B.symplecticNondegenerateSubspaces e)
  have hCardPairR :
      (Nat.card {p : B.symplecticNondegenerateSubspaces e ×
            B.symplecticNondegenerateSubspaces e' //
          p.1.1 ⊓ p.2.1 = ⊥ ∧ (B.restrict (p.1.1 ⊔ p.2.1)).Nondegenerate} : ℝ) /
        ((Nat.card (B.symplecticNondegenerateSubspaces e) : ℝ) *
          (Nat.card (B.symplecticNondegenerateSubspaces e') : ℝ)) =
      (Nat.card (Good U₀') : ℝ) /
        (Nat.card (B.symplecticNondegenerateSubspaces e') : ℝ) := by
    rw [hCardPair, Nat.cast_mul, mul_div_mul_left _ _ hSe_pos.ne']
  rw [hCardPairR]
  exact symplectic_complement_proportion_gt hB hnd he' he2 he'2 hd U₀'

section Witness

/-- Concrete instantiation of `symplectic_directSum_proportion_ge` on
`(𝔽₂⁴, stdSymplecticFormZModTwo)` with `e = 2, e' = 2`, giving proportion `> 1 / 6`. -/
theorem stdSymplecticFormZModTwo_directSum_proportion_gt :
    (1 : ℝ) / 6 <
      (Nat.card {p : stdSymplecticFormZModTwo.symplecticNondegenerateSubspaces 2 ×
            stdSymplecticFormZModTwo.symplecticNondegenerateSubspaces 2 //
          p.1.1 ⊓ p.2.1 = ⊥ ∧ (stdSymplecticFormZModTwo.restrict (p.1.1 ⊔ p.2.1)).Nondegenerate} :
          ℝ) /
        ((Nat.card (stdSymplecticFormZModTwo.symplecticNondegenerateSubspaces 2) : ℝ) *
          (Nat.card (stdSymplecticFormZModTwo.symplecticNondegenerateSubspaces 2) : ℝ)) := by
  have hdim : Module.finrank (ZMod 2) ((Fin 2 ⊕ Fin 2) → ZMod 2) = 2 + 2 := by
    simp
  have hprop := symplectic_directSum_proportion_ge isAlt_stdSymplecticFormZModTwo
    nondegenerate_stdSymplecticFormZModTwo (e := 2) (e' := 2) (by decide) (by decide)
    (by decide) (by decide) hdim
  have hz2 : Nat.card (ZMod 2) = 2 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [hz2] at hprop
  norm_num at hprop
  exact hprop

end Witness

end ProportionBounds

end LinearMap.BilinForm

end PaperLib
