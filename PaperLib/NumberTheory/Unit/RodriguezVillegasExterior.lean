/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.ExteriorPower.L1Norm
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import TauCeti.NumberTheory.Height.NumberField

import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.NumberTheory.NumberField.Units.Height
import TauCeti.NumberTheory.NumberField.Units.Log.Embedding

/-!
# Exterior-Product Logarithmic Unit Conjectures of Rodriguez Villegas

This module defines the full archimedean logarithmic embedding $\Lambda_{S_\infty}(K)$ of the unit
group $\mathcal{O}_K^\times$ of a number field $K$, and states the two open conjectures on
exterior products and $\ell^1$ norms of independent unit logarithms studied by Akhtari and Vaaler
(building on Rodriguez Villegas, Chinburg–Friedman–Sundstrom, and Lehmer), using the canonical
exterior $\ell^1$ norm `exteriorPower.l1Norm` from `PaperLib.LinearAlgebra.ExteriorPower.L1Norm`:

1. **Full archimedean logarithmic lattice** (`PaperLib.NumberField.InfinitePlace.archLogEmbedding`,
   `PaperLib.NumberField.InfinitePlace.archLogLattice`): the homomorphism
   $u \mapsto (d_w \log |u|_w)_{w \in S_\infty(K)}$ from $\mathcal{O}_K^\times$ into
   $\mathbb{R}^{S_\infty(K)}$, its image $\Lambda_{S_\infty}(K)$ of rank
   `NumberField.Units.rank K`, the product formula $\sum_w (\boldsymbol{\alpha})_w = 0$, the Weil
   height identity $\sum_w |(\boldsymbol{\alpha})_w| = 2 [K : \mathbb{Q}] h(\alpha)$, and the
   equivalence between $\mathbb{R}$-linear independence and $\mathbb{Z}$-linear independence in
   $\Lambda_{S_\infty}(K)$.
2. **Open conjectures** (`PaperLib.NumberField.RodriguezVillegasExteriorConjecture` and
   `PaperLib.NumberField.UnitExteriorL1Conjecture`):
   - *Rodriguez Villegas's exterior-product conjecture*: existence of absolute constants
     $c_0 > 0$ and $c_1 > 1$ such that for every number field $K$ with $|S_\infty(K)| \ge 2$,
     every $1 \le q \le \mathrm{rank}\,\Lambda_{S_\infty}(K)$, and all linearly independent
     $\boldsymbol{\alpha}_1, \dots, \boldsymbol{\alpha}_q \in \Lambda_{S_\infty}(K)$,
     $c_0 c_1^q \le \|\boldsymbol{\alpha}_1 \wedge \cdots \wedge \boldsymbol{\alpha}_q\|_1$.
   - *Product-of-$\ell^1$-norms unit conjecture*: existence of absolute constants $e_0 > 0$ and
     $e_1 > 1$ such that $e_0 e_1^q \le \prod_{j=1}^q \|\boldsymbol{\alpha}_j\|_1$ under the same
     hypotheses, together with the $q = 1$ reduction to Lehmer's height problem.

## Main declarations

* `PaperLib.NumberField.InfinitePlace.archLogEmbedding`,
  `PaperLib.NumberField.InfinitePlace.archLogEmbedding_def`,
  `PaperLib.NumberField.InfinitePlace.archLogEmbedding_apply`,
  `PaperLib.NumberField.InfinitePlace.sum_archLogEmbedding_eq_zero`,
  `PaperLib.NumberField.InfinitePlace.sum_abs_archLogEmbedding_eq_two_mul_logHeight₁`,
  `PaperLib.NumberField.InfinitePlace.archLogEmbedding_eq_zero_iff`,
  `PaperLib.NumberField.InfinitePlace.archLogLattice`,
  `PaperLib.NumberField.InfinitePlace.archLogLattice_def`,
  `PaperLib.NumberField.InfinitePlace.mem_archLogLattice_iff`,
  `PaperLib.NumberField.InfinitePlace.archLogEmbedding_mem_archLogLattice`,
  `PaperLib.NumberField.InfinitePlace.finrank_archLogLattice`,
  `PaperLib.NumberField.InfinitePlace.linearIndependent_iff_int_of_mem_archLogLattice`.
* `PaperLib.NumberField.RodriguezVillegasExteriorConjecture`,
  `PaperLib.NumberField.rodriguezVillegasExteriorConjecture_def`,
  `PaperLib.NumberField.rodriguezVillegasExteriorConjecture_iff`,
  `PaperLib.NumberField.UnitExteriorL1Conjecture`,
  `PaperLib.NumberField.unitExteriorL1Conjecture_def`,
  `PaperLib.NumberField.unitExteriorL1Conjecture_iff`,
  `PaperLib.NumberField.exists_pos_le_two_mul_logHeight₁_of_rodriguezVillegasExteriorConjecture`.
-/

public section

open Finset Height Module NumberField
open scoped BigOperators

namespace PaperLib.NumberField

/-! ### 1. Full Archimedean Logarithmic Embedding and Lattice $\Lambda_{S_\infty}(K)$ -/

namespace InfinitePlace

variable (K : Type*) [Field K] [NumberField K]

/-- The full archimedean logarithmic embedding
$\alpha \mapsto (d_w \log |\alpha|_w)_{w \in S_\infty(K)}$ of the unit group $\mathcal{O}_K^\times$
into $\mathbb{R}^{S_\infty(K)}$, where $d_w = [K_w : \mathbb{R}] \in \{1, 2\}$ is the
multiplicity of the infinite place $w$. -/
noncomputable def archLogEmbedding :
    Additive (𝓞 K)ˣ →+ (_root_.NumberField.InfinitePlace K → ℝ) where
  toFun u := fun w ↦ (w.mult : ℝ) * Real.log (w (u.toMul : K))
  map_zero' := by ext w; simp
  map_add' u v := by ext w; simp [Real.log_mul, mul_add]

omit [NumberField K] in
/-- Definitional unfolding of `PaperLib.NumberField.InfinitePlace.archLogEmbedding`. -/
theorem archLogEmbedding_def (u : Additive (𝓞 K)ˣ) :
    archLogEmbedding K u = fun w ↦ (w.mult : ℝ) * Real.log (w (u.toMul : K)) := by
  rfl

omit [NumberField K] in
/-- Evaluation of `PaperLib.NumberField.InfinitePlace.archLogEmbedding` on `Additive.ofMul u`. -/
@[simp, grind =]
theorem archLogEmbedding_apply (u : (𝓞 K)ˣ) (w : _root_.NumberField.InfinitePlace K) :
    archLogEmbedding K (Additive.ofMul u) w = (w.mult : ℝ) * Real.log (w (u : K)) := by
  rfl

variable {K}

/-- By the product formula, the coordinates of `archLogEmbedding K u` sum to `0`. -/
theorem sum_archLogEmbedding_eq_zero (u : Additive (𝓞 K)ˣ) :
    ∑ w : _root_.NumberField.InfinitePlace K, archLogEmbedding K u w = 0 := by
  have h := TauCeti.NumberField.Units.sum_logSpaceExtend
    (_root_.NumberField.Units.logEmbedding K (Additive.ofMul u.toMul))
  rw [TauCeti.NumberField.Units.logSpaceExtend_logEmbedding] at h
  exact h

/-- The $\ell^1$ norm of `archLogEmbedding K u` equals twice the logarithmic Weil height
relative to `K`, and hence $2 [K : \mathbb{Q}] h(\alpha)$. -/
theorem sum_abs_archLogEmbedding_eq_two_mul_logHeight₁ (u : Additive (𝓞 K)ˣ) :
    ∑ w : _root_.NumberField.InfinitePlace K, |archLogEmbedding K u w| =
      2 * Height.logHeight₁ ((u.toMul : 𝓞 K) : K) := by
  simpa [archLogEmbedding_def, abs_mul, Nat.abs_cast] using
    (TauCeti.NumberField.Units.two_mul_logHeight₁_eq_sum_mult_mul_abs_log u.toMul).symm

/-- An algebraic unit lies in the kernel of `archLogEmbedding K` if and only if it is torsion. -/
theorem archLogEmbedding_eq_zero_iff (u : Additive (𝓞 K)ˣ) :
    archLogEmbedding K u = 0 ↔ IsOfFinOrder u.toMul := by
  have hsum : ∑ w : _root_.NumberField.InfinitePlace K, |archLogEmbedding K u w| = 0 ↔
      archLogEmbedding K u = 0 := by
    rw [Fintype.sum_eq_zero_iff_of_nonneg (fun w ↦ abs_nonneg (archLogEmbedding K u w))]
    simp [funext_iff]
  rw [← hsum, sum_abs_archLogEmbedding_eq_two_mul_logHeight₁, mul_eq_zero,
    or_iff_right (by norm_num), _root_.NumberField.Units.logHeight₁_eq_zero_iff,
    _root_.NumberField.Units.torsion, CommGroup.mem_torsion]

variable (K)

/-- The archimedean logarithmic lattice $\Lambda_{S_\infty}(K) \subseteq \mathbb{R}^{S_\infty(K)}$
of a number field $K$. -/
noncomputable def archLogLattice : Submodule ℤ (_root_.NumberField.InfinitePlace K → ℝ) :=
  (archLogEmbedding K).toIntLinearMap.range

omit [NumberField K] in
/-- Definitional unfolding of `PaperLib.NumberField.InfinitePlace.archLogLattice`. -/
theorem archLogLattice_def :
    archLogLattice K = (archLogEmbedding K).toIntLinearMap.range := by
  rfl

variable {K}

omit [NumberField K] in
/-- Membership in `PaperLib.NumberField.InfinitePlace.archLogLattice K`. -/
@[grind =]
theorem mem_archLogLattice_iff {x : _root_.NumberField.InfinitePlace K → ℝ} :
    x ∈ archLogLattice K ↔ ∃ u : (𝓞 K)ˣ, archLogEmbedding K (Additive.ofMul u) = x :=
  ⟨fun ⟨u, hu⟩ ↦ ⟨u.toMul, hu⟩, fun ⟨u, hu⟩ ↦ ⟨Additive.ofMul u, hu⟩⟩

omit [NumberField K] in
/-- Every image of `archLogEmbedding K` belongs to `archLogLattice K`. -/
@[simp]
theorem archLogEmbedding_mem_archLogLattice (u : Additive (𝓞 K)ˣ) :
    archLogEmbedding K u ∈ archLogLattice K :=
  ⟨u, rfl⟩

/-- The `ℤ`-rank of `archLogLattice K` equals `NumberField.Units.rank K`. -/
theorem finrank_archLogLattice :
    Module.finrank ℤ (archLogLattice K) = _root_.NumberField.Units.rank K := by
  classical
  let φ : (_root_.NumberField.InfinitePlace K → ℝ) →ₗ[ℝ]
      _root_.NumberField.Units.dirichletUnitTheorem.logSpace K :=
    { toFun := fun x w ↦ x w.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let e : archLogLattice K ≃ₗ[ℤ] _root_.NumberField.Units.unitLattice K :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨φ x, by
        obtain ⟨u, rfl⟩ := mem_archLogLattice_iff.mp hx
        exact ⟨Additive.ofMul u, Submodule.mem_top, rfl⟩⟩
      invFun := fun ⟨y, hy⟩ ↦
        ⟨TauCeti.NumberField.Units.logSpaceExtend K y, by
          obtain ⟨u, rfl⟩ := TauCeti.NumberField.Units.mem_unitLattice_iff.mp hy
          rw [TauCeti.NumberField.Units.logSpaceExtend_logEmbedding]
          exact archLogEmbedding_mem_archLogLattice (Additive.ofMul u)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
        obtain ⟨u, rfl⟩ := mem_archLogLattice_iff.mp hx
        exact TauCeti.NumberField.Units.logSpaceExtend_eq_self (sum_archLogEmbedding_eq_zero _)
      right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext <| by
        obtain ⟨u, rfl⟩ := TauCeti.NumberField.Units.mem_unitLattice_iff.mp hy
        ext w
        simp [φ] }
  exact e.finrank_eq.trans (_root_.NumberField.Units.unitLattice_rank K)

/-- On points of `archLogLattice K`, $\mathbb{R}$-linear independence is equivalent to
$\mathbb{Z}$-linear independence. -/
theorem linearIndependent_iff_int_of_mem_archLogLattice {ι : Type*} [Finite ι]
    {α : ι → _root_.NumberField.InfinitePlace K → ℝ} (hα : ∀ j, α j ∈ archLogLattice K) :
    LinearIndependent ℝ α ↔ LinearIndependent ℤ α := by
  classical
  cases nonempty_fintype ι
  refine ⟨fun h ↦ h.restrict_scalars' ℤ, fun hℤ ↦ ?_⟩
  let φ : (_root_.NumberField.InfinitePlace K → ℝ) →ₗ[ℝ]
      _root_.NumberField.Units.dirichletUnitTheorem.logSpace K :=
    { toFun := fun x w ↦ x w.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  set v := φ ∘ α
  have hvℤ : LinearIndependent ℤ v := by
    refine Fintype.linearIndependent_iff.mpr fun z hz ↦ ?_
    have hmem : (∑ j, z j • α j) ∈ archLogLattice K :=
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (z j) (hα j)
    obtain ⟨u, hu⟩ := mem_archLogLattice_iff.mp hmem
    have hu0 :
        _root_.NumberField.Units.logEmbedding K (Additive.ofMul u) = 0 := by
      ext w
      have hw := congrFun hz w
      have huw := congrFun hu w.1
      simp only [v, Function.comp_apply, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at hw
      simp only [Finset.sum_apply, Pi.smul_apply] at huw
      rw [archLogEmbedding_apply] at huw
      change (archLogEmbedding K (Additive.ofMul u)) w.1 = 0
      rw [archLogEmbedding_apply, huw]
      exact hw
    have hsum0 : (∑ j, z j • α j) = 0 := by
      have hext := TauCeti.NumberField.Units.logSpaceExtend_logEmbedding u
      rw [hu0, map_zero] at hext
      rw [← hu]
      ext w
      rw [archLogEmbedding_apply]
      exact (congrFun hext w).symm
    exact Fintype.linearIndependent_iff.mp hℤ z hsum0
  have hle : Submodule.span ℤ (Set.range v) ≤ _root_.NumberField.Units.unitLattice K := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    obtain ⟨u, hu⟩ := mem_archLogLattice_iff.mp (hα j)
    exact ⟨Additive.ofMul u, Submodule.mem_top, by ext w; simp [v, φ, ← hu]⟩
  have hdisc : DiscreteTopology (Submodule.span ℤ (Set.range v)) :=
    DiscreteTopology.of_subset
      (s := (_root_.NumberField.Units.unitLattice K :
        Set (_root_.NumberField.Units.dirichletUnitTheorem.logSpace K)))
      (inferInstanceAs (DiscreteTopology (_root_.NumberField.Units.unitLattice K))) hle
  have hℤrank : Set.finrank ℤ (Set.range v) = Fintype.card ι :=
    (linearIndependent_iff_card_eq_finrank_span.mp hvℤ).symm
  have hℝrank : Set.finrank ℝ (Set.range v) = Set.finrank ℤ (Set.range v) :=
    Real.finrank_eq_int_finrank_of_discrete hdisc
  have hvℝ : LinearIndependent ℝ v :=
    linearIndependent_iff_card_eq_finrank_span.mpr (hℝrank.trans hℤrank).symm
  exact LinearIndependent.of_comp φ hvℝ

end InfinitePlace

/-! ### 2. Open Conjectures on Unit Exterior Products -/

section Conjectures

universe u

/-- **Rodriguez Villegas's Exterior-Product Conjecture**: there exist absolute constants
$c_0 > 0$ and $c_1 > 1$ such that for every algebraic number field $K$ with at least two infinite
places, every integer $1 \le q \le \mathrm{rank}\,\Lambda_{S_\infty}(K)$, and all linearly
independent points $\boldsymbol{\alpha}_1, \dots, \boldsymbol{\alpha}_q \in \Lambda_{S_\infty}(K)$,
$$c_0 c_1^q \le \|\boldsymbol{\alpha}_1 \wedge \cdots \wedge \boldsymbol{\alpha}_q\|_1.$$

Reference: Shabnam Akhtari and Jeffrey D. Vaaler, *A bound for the exterior product of $S$-units*,
*Algebra & Number Theory* 18 (2024), 1589–1610, Section 6, following F. Rodriguez Villegas and
Chinburg–Friedman–Sundstrom (2019). -/
def RodriguezVillegasExteriorConjecture : Prop :=
  ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 1 < c₁ ∧
    ∀ (K : Type u) [Field K] [NumberField K],
      2 ≤ Fintype.card (_root_.NumberField.InfinitePlace K) →
      ∀ {q : ℕ}, 1 ≤ q → q ≤ Module.finrank ℤ (InfinitePlace.archLogLattice K) →
      ∀ α : Fin q → (_root_.NumberField.InfinitePlace K → ℝ),
        (∀ j, α j ∈ InfinitePlace.archLogLattice K) →
        LinearIndependent ℝ α →
        c₀ * c₁ ^ q ≤ exteriorPower.l1Norm q (exteriorPower.ιMulti ℝ q α)

/-- Definitional unfolding of `PaperLib.NumberField.RodriguezVillegasExteriorConjecture`. -/
theorem rodriguezVillegasExteriorConjecture_def :
    RodriguezVillegasExteriorConjecture.{u} ↔
      ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 1 < c₁ ∧
        ∀ (K : Type u) [Field K] [NumberField K],
          2 ≤ Fintype.card (_root_.NumberField.InfinitePlace K) →
          ∀ {q : ℕ}, 1 ≤ q → q ≤ Module.finrank ℤ (InfinitePlace.archLogLattice K) →
          ∀ α : Fin q → (_root_.NumberField.InfinitePlace K → ℝ),
            (∀ j, α j ∈ InfinitePlace.archLogLattice K) →
            LinearIndependent ℝ α →
            c₀ * c₁ ^ q ≤ exteriorPower.l1Norm q (exteriorPower.ιMulti ℝ q α) := by
  rfl

/-- Reformulation of `PaperLib.NumberField.RodriguezVillegasExteriorConjecture` using
`NumberField.Units.rank K` and $\mathbb{Z}$-linear independence in $\Lambda_{S_\infty}(K)$. -/
theorem rodriguezVillegasExteriorConjecture_iff :
    RodriguezVillegasExteriorConjecture.{u} ↔
      ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 1 < c₁ ∧
        ∀ (K : Type u) [Field K] [NumberField K],
          2 ≤ Fintype.card (_root_.NumberField.InfinitePlace K) →
          ∀ {q : ℕ}, 1 ≤ q → q ≤ _root_.NumberField.Units.rank K →
          ∀ α : Fin q → (_root_.NumberField.InfinitePlace K → ℝ),
            (∀ j, α j ∈ InfinitePlace.archLogLattice K) →
            LinearIndependent ℤ α →
            c₀ * c₁ ^ q ≤ exteriorPower.l1Norm q (exteriorPower.ιMulti ℝ q α) := by
  rw [rodriguezVillegasExteriorConjecture_def]
  refine exists_congr fun c₀ ↦ exists_congr fun c₁ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦
      forall_congr' fun K ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
        forall_congr' fun _ ↦ forall_congr' fun q ↦ forall_congr' fun _ ↦ ?_
  rw [InfinitePlace.finrank_archLogLattice]
  refine forall_congr' fun _ ↦ forall_congr' fun α ↦ forall_congr' fun hα ↦ ?_
  rw [InfinitePlace.linearIndependent_iff_int_of_mem_archLogLattice hα]

/-- **Product-of-$\ell^1$-Norms Unit Conjecture**: there exist absolute constants $e_0 > 0$ and
$e_1 > 1$ such that for every algebraic number field $K$ with at least two infinite places, every
integer $1 \le q \le \mathrm{rank}\,\Lambda_{S_\infty}(K)$, and all linearly independent points
$\boldsymbol{\alpha}_1, \dots, \boldsymbol{\alpha}_q \in \Lambda_{S_\infty}(K)$,
$$e_0 e_1^q \le \prod_{j = 1}^q \|\boldsymbol{\alpha}_j\|_1.$$

Reference: Shabnam Akhtari and Jeffrey D. Vaaler, *A bound for the exterior product of $S$-units*,
*Algebra & Number Theory* 18 (2024), 1589–1610, Section 6. -/
def UnitExteriorL1Conjecture : Prop :=
  ∃ e₀ e₁ : ℝ, 0 < e₀ ∧ 1 < e₁ ∧
    ∀ (K : Type u) [Field K] [NumberField K],
      2 ≤ Fintype.card (_root_.NumberField.InfinitePlace K) →
      ∀ {q : ℕ}, 1 ≤ q → q ≤ Module.finrank ℤ (InfinitePlace.archLogLattice K) →
      ∀ α : Fin q → (_root_.NumberField.InfinitePlace K → ℝ),
        (∀ j, α j ∈ InfinitePlace.archLogLattice K) →
        LinearIndependent ℝ α →
        e₀ * e₁ ^ q ≤ ∏ j : Fin q, ∑ w : _root_.NumberField.InfinitePlace K, |α j w|

/-- Definitional unfolding of `PaperLib.NumberField.UnitExteriorL1Conjecture`. -/
theorem unitExteriorL1Conjecture_def :
    UnitExteriorL1Conjecture.{u} ↔
      ∃ e₀ e₁ : ℝ, 0 < e₀ ∧ 1 < e₁ ∧
        ∀ (K : Type u) [Field K] [NumberField K],
          2 ≤ Fintype.card (_root_.NumberField.InfinitePlace K) →
          ∀ {q : ℕ}, 1 ≤ q → q ≤ Module.finrank ℤ (InfinitePlace.archLogLattice K) →
          ∀ α : Fin q → (_root_.NumberField.InfinitePlace K → ℝ),
            (∀ j, α j ∈ InfinitePlace.archLogLattice K) →
            LinearIndependent ℝ α →
            e₀ * e₁ ^ q ≤ ∏ j : Fin q, ∑ w : _root_.NumberField.InfinitePlace K, |α j w| := by
  rfl

/-- Reformulation of `PaperLib.NumberField.UnitExteriorL1Conjecture` using
`NumberField.Units.rank K` and $\mathbb{Z}$-linear independence in $\Lambda_{S_\infty}(K)$. -/
theorem unitExteriorL1Conjecture_iff :
    UnitExteriorL1Conjecture.{u} ↔
      ∃ e₀ e₁ : ℝ, 0 < e₀ ∧ 1 < e₁ ∧
        ∀ (K : Type u) [Field K] [NumberField K],
          2 ≤ Fintype.card (_root_.NumberField.InfinitePlace K) →
          ∀ {q : ℕ}, 1 ≤ q → q ≤ _root_.NumberField.Units.rank K →
          ∀ α : Fin q → (_root_.NumberField.InfinitePlace K → ℝ),
            (∀ j, α j ∈ InfinitePlace.archLogLattice K) →
            LinearIndependent ℤ α →
            e₀ * e₁ ^ q ≤ ∏ j : Fin q, ∑ w : _root_.NumberField.InfinitePlace K, |α j w| := by
  rw [unitExteriorL1Conjecture_def]
  refine exists_congr fun e₀ ↦ exists_congr fun e₁ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦
      forall_congr' fun K ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
        forall_congr' fun _ ↦ forall_congr' fun q ↦ forall_congr' fun _ ↦ ?_
  rw [InfinitePlace.finrank_archLogLattice]
  refine forall_congr' fun _ ↦ forall_congr' fun α ↦ forall_congr' fun hα ↦ ?_
  rw [InfinitePlace.linearIndependent_iff_int_of_mem_archLogLattice hα]

/-- Conditional $q = 1$ specialization: assuming
`PaperLib.NumberField.RodriguezVillegasExteriorConjecture`, there is an absolute constant $c > 0$
such that every non-torsion unit $u \in \mathcal{O}_K^\times$ in any number field $K$ with
$|S_\infty(K)| \ge 2$ satisfies $c \le 2 [K : \mathbb{Q}] h(u)$ (Lehmer's height lower bound for
units). -/
theorem exists_pos_le_two_mul_logHeight₁_of_rodriguezVillegasExteriorConjecture
    (hConj : RodriguezVillegasExteriorConjecture.{u}) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (K : Type u) [Field K] [NumberField K],
        2 ≤ Fintype.card (_root_.NumberField.InfinitePlace K) →
        ∀ u : (𝓞 K)ˣ, ¬ IsOfFinOrder u →
          c ≤ 2 * (Module.finrank ℚ K : ℝ) *
            _root_.NumberField.absLogHeight₁ ((u : 𝓞 K) : K) := by
  classical
  obtain ⟨c₀, c₁, hc₀, hc₁, hspec⟩ := (rodriguezVillegasExteriorConjecture_iff).mp hConj
  refine ⟨c₀ * c₁, mul_pos hc₀ (zero_lt_one.trans hc₁), fun K _ _ hcard u hu ↦ ?_⟩
  have hrank : 1 ≤ _root_.NumberField.Units.rank K := by
    rw [_root_.NumberField.Units.rank]
    have hcard_sub : Fintype.card {w : _root_.NumberField.InfinitePlace K //
        w ≠ _root_.NumberField.Units.dirichletUnitTheorem.w₀ (K := K)} =
        Fintype.card (_root_.NumberField.InfinitePlace K) - 1 := Fintype.card_subtype_compl _
    omega
  let α : Fin 1 → (_root_.NumberField.InfinitePlace K → ℝ) :=
    fun _ ↦ InfinitePlace.archLogEmbedding K (Additive.ofMul u)
  have hα_mem : ∀ j, α j ∈ InfinitePlace.archLogLattice K :=
    fun _ ↦ InfinitePlace.archLogEmbedding_mem_archLogLattice _
  have hα_ne : α 0 ≠ 0 := by
    intro h0
    exact hu ((InfinitePlace.archLogEmbedding_eq_zero_iff (Additive.ofMul u)).mp h0)
  have hα_ind : LinearIndependent ℤ α := by
    refine Fintype.linearIndependent_iff.mpr fun z hz i ↦ ?_
    fin_cases i
    have hz0 : z 0 • α 0 = 0 := by simpa [α] using hz
    by_contra hne
    have h0 : α 0 = 0 := by
      ext w
      have hw := congrFun hz0 w
      simp only [Pi.smul_apply, ← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul, Pi.zero_apply,
        mul_eq_zero, Int.cast_eq_zero] at hw
      exact hw.resolve_left hne
    exact hα_ne h0
  have hbound := hspec K hcard (q := 1) le_rfl hrank α hα_mem hα_ind
  rw [pow_one, exteriorPower.l1Norm_iotaMulti_fin_one] at hbound
  have hht := InfinitePlace.sum_abs_archLogEmbedding_eq_two_mul_logHeight₁ (Additive.ofMul u)
  have habs : (Module.finrank ℚ K : ℝ) * _root_.NumberField.absLogHeight₁ ((u : 𝓞 K) : K) =
      Height.logHeight₁ ((u : 𝓞 K) : K) := by
    rw [_root_.NumberField.absLogHeight₁_eq_div, mul_div_cancel₀]
    exact Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  calc c₀ * c₁ ≤ ∑ w : _root_.NumberField.InfinitePlace K, |α 0 w| := hbound
    _ = 2 * Height.logHeight₁ ((u : 𝓞 K) : K) := hht
    _ = 2 * (Module.finrank ℚ K : ℝ) * _root_.NumberField.absLogHeight₁ ((u : 𝓞 K) : K) := by
        rw [← habs]; ring

end Conjectures

end PaperLib.NumberField
