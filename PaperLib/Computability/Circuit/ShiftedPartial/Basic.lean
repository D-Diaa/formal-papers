/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Computability.Circuit.Arithmetic.Border
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import PaperLib.Algebra.MvPolynomial.HasseDeriv

import CslibFrontier.Foundations.LinearAlgebra.Rank
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Computability.Circuit.BorderAlgebra

/-!
# Characteristic-Free Shifted Partial Derivative Spaces and Border Semicontinuity

This module develops the $(k, \ell)$-shifted partial derivative space
$\langle \partial^{=k} f \rangle_{\le \ell}$ and its dimension measure $\Gamma_{k,\ell}(f)$
over an arbitrary commutative semiring or field $F$ (of characteristic $0$ or any prime $p$),
using Hasse--Schmidt divided-power partial derivatives `MvPolynomial.hasseDeriv` characterized
by coefficient extraction in $f(x + y)$ (`MvPolynomial.taylor X (MvPolynomial.map C f)`).

## Main definitions

* `PaperLib.Computability.Circuit.shiftedPartialSpace`: the $(k, \ell)$-shifted partial
  derivative subspace
  $\mathrm{span}_R \{ x^\beta \cdot D^\alpha(f) : |\alpha| = k, |\beta| \le \ell \}$.
* `PaperLib.Computability.Circuit.shiftedPartialDim`: the dimension measure
  $\Gamma_{k,\ell}(f) = \mathrm{finrank}_R \langle \partial^{=k} f \rangle_{\le \ell}$.
* `PaperLib.Computability.Circuit.mvLinearAlgHom`,
  `PaperLib.Computability.Circuit.mvLinearEquiv`: linear change-of-variables endomorphisms and
  automorphisms induced by matrices in $\mathrm{GL}_\sigma(F)$.

## Main results

* `PaperLib.Computability.Circuit.shiftedPartialSpace_eq_span_taylorCoeff`: characterization of
  $\langle \partial^{=k} f \rangle_{\le \ell}$ via coefficient extraction in $f(x + y)$.
* `PaperLib.Computability.Circuit.shiftedPartialDim_add_le`: subadditivity
  $\Gamma_{k,\ell}(f + g) \le \Gamma_{k,\ell}(f) + \Gamma_{k,\ell}(g)$.
* `PaperLib.Computability.Circuit.shiftedPartialDim_smul`,
  `PaperLib.Computability.Circuit.shiftedPartialDim_eq_zero_of_totalDegree_lt`,
  `PaperLib.Computability.Circuit.shiftedPartialDim_le_card_monomials`: scaling invariance,
  degree vanishing, and ambient monomial-count upper bounds.
* `PaperLib.Computability.Circuit.shiftedPartialDim_rename_le`,
  `PaperLib.Computability.Circuit.shiftedPartialDim_rename_equiv`,
  `PaperLib.Computability.Circuit.shiftedPartialDim_mvLinearEquiv`: invariance under variable
  bijections and invertible linear changes of variables $\mathrm{GL}_\sigma(F)$.
* `PaperLib.Computability.Circuit.Approximates.shiftedPartialDim_le`,
  `PaperLib.Computability.Circuit.shiftedPartialDim_le_of_evalZero_family`,
  `PaperLib.Computability.Circuit.shiftedPartialDim_le_sSup_of_evalZero_family`: lower
  semicontinuity under both $\varepsilon$-adic Laurent-series border approximation (`Approximates`)
  and one-parameter polynomial-family (Zariski) specialization.

## References

* X. Chen, N. Kayal, and A. Wigderson, *Partial Derivatives in Arithmetic Complexity and Beyond*,
  Foundations and Trends in Theoretical Computer Science, Now Publishers, 2010,
  `doi:10.1561/9781601984814`.
* A. Gupta, P. Kamath, N. Kayal, and R. Saptharishi, *Approaching the chasm at depth four*,
  J. ACM 63 (2016), no. 4, Art. 33.
-/

public section

namespace PaperLib.Computability.Circuit

open Finset MvPolynomial Cslib.Circuits.Arithmetic
open scoped LaurentSeries

/-! ### 1. Shifted Partial Derivative Space and Basic API -/

section Space

variable (R : Type*) [CommSemiring R] {σ : Type*}

/-- The $(k, \ell)$-shifted partial derivative subspace
`⟨∂^{=k} f⟩_{≤ ℓ} = span_R { x^β * D^α(f) : |α| = k, |β| ≤ ℓ }`
in `MvPolynomial σ R`, using Hasse–Schmidt divided-power partial derivatives. -/
@[expose] noncomputable def shiftedPartialSpace (k ℓ : ℕ) (f : MvPolynomial σ R) :
    Submodule R (MvPolynomial σ R) :=
  Submodule.span R
    { p | ∃ (α β : σ →₀ ℕ), α.degree = k ∧ β.degree ≤ ℓ ∧
      p = MvPolynomial.monomial β 1 * MvPolynomial.hasseDeriv α f }

/-- Definitional expansion of `shiftedPartialSpace`. -/
theorem shiftedPartialSpace_def (k ℓ : ℕ) (f : MvPolynomial σ R) :
    shiftedPartialSpace R k ℓ f = Submodule.span R
      { p | ∃ (α β : σ →₀ ℕ), α.degree = k ∧ β.degree ≤ ℓ ∧
        p = MvPolynomial.monomial β 1 * MvPolynomial.hasseDeriv α f } :=
  rfl

variable {R}

/-- Every shifted Hasse derivative `x^β * D^α(f)` with `α.degree = k` and `β.degree ≤ ℓ`
belongs to `shiftedPartialSpace R k ℓ f`. -/
theorem monomial_mul_hasseDeriv_mem_shiftedPartialSpace {k ℓ : ℕ} (f : MvPolynomial σ R)
    {α β : σ →₀ ℕ} (hα : α.degree = k) (hβ : β.degree ≤ ℓ) :
    MvPolynomial.monomial β 1 * MvPolynomial.hasseDeriv α f ∈ shiftedPartialSpace R k ℓ f :=
  Submodule.subset_span ⟨α, β, hα, hβ, rfl⟩

/-- When `ℓ = 0`, `D^α(f)` with `α.degree = k` lies in `shiftedPartialSpace R k 0 f`. -/
theorem hasseDeriv_mem_shiftedPartialSpace_zero {k : ℕ} (f : MvPolynomial σ R)
    {α : σ →₀ ℕ} (hα : α.degree = k) :
    MvPolynomial.hasseDeriv α f ∈ shiftedPartialSpace R k 0 f := by
  have h := monomial_mul_hasseDeriv_mem_shiftedPartialSpace (R := R) (ℓ := 0) f hα (β := 0)
    (by simp)
  simpa using h

/-- Shifted partial spaces are monotone in the shift degree bound `ℓ`. -/
theorem shiftedPartialSpace_mono_right (k : ℕ) {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂)
    (f : MvPolynomial σ R) :
    shiftedPartialSpace R k ℓ₁ f ≤ shiftedPartialSpace R k ℓ₂ f := by
  refine Submodule.span_mono ?_
  rintro p ⟨α, β, hα, hβ, rfl⟩
  exact ⟨α, β, hα, hβ.trans hℓ, rfl⟩

/-- Characterization of `shiftedPartialSpace` via coefficient extraction `[y^α] f(x + y)` in the
universal Taylor polynomial `MvPolynomial.taylor X (MvPolynomial.map C f)`. -/
theorem shiftedPartialSpace_eq_span_taylorCoeff (k ℓ : ℕ) (f : MvPolynomial σ R) :
    shiftedPartialSpace R k ℓ f = Submodule.span R
      { p | ∃ (α β : σ →₀ ℕ), α.degree = k ∧ β.degree ≤ ℓ ∧
        p = MvPolynomial.monomial β 1 *
          (MvPolynomial.taylor (MvPolynomial.X : σ → MvPolynomial σ R)
            (MvPolynomial.map MvPolynomial.C f)).coeff α } := by
  simp only [shiftedPartialSpace_def, MvPolynomial.coeff_taylor_X_map_C]

/-- Membership criterion for `shiftedPartialSpace R k ℓ f` via spanning. -/
theorem mem_shiftedPartialSpace_iff {k ℓ : ℕ} {f p : MvPolynomial σ R} :
    p ∈ shiftedPartialSpace R k ℓ f ↔ p ∈ Submodule.span R
      { q | ∃ (α β : σ →₀ ℕ), α.degree = k ∧ β.degree ≤ ℓ ∧
        q = MvPolynomial.monomial β 1 * MvPolynomial.hasseDeriv α f } :=
  Iff.rfl

/-- The shifted partial space of the zero polynomial is `⊥`. -/
@[simp, grind =]
theorem shiftedPartialSpace_zero (k ℓ : ℕ) :
    shiftedPartialSpace R k ℓ (0 : MvPolynomial σ R) = ⊥ := by
  rw [shiftedPartialSpace_def, Submodule.span_eq_bot]
  rintro _ ⟨α, β, _, _, rfl⟩
  simp

/-- Any polynomial of total degree strictly less than `k` has trivial `(k, ℓ)`-shifted partial
space `⊥`. -/
theorem shiftedPartialSpace_eq_bot_of_totalDegree_lt {k ℓ : ℕ} {f : MvPolynomial σ R}
    (hf : f.totalDegree < k) :
    shiftedPartialSpace R k ℓ f = ⊥ := by
  rw [shiftedPartialSpace_def, Submodule.span_eq_bot]
  rintro _ ⟨α, β, hα, _, rfl⟩
  rw [MvPolynomial.hasseDeriv_eq_zero_of_totalDegree_lt (hα ▸ hf), mul_zero]

/-- Subadditivity at the subspace level:
`⟨∂^{=k}(f + g)⟩_{≤ ℓ} ≤ ⟨∂^{=k} f⟩_{≤ ℓ} ⊔ ⟨∂^{=k} g⟩_{≤ ℓ}`. -/
theorem shiftedPartialSpace_add_le (k ℓ : ℕ) (f g : MvPolynomial σ R) :
    shiftedPartialSpace R k ℓ (f + g) ≤
      shiftedPartialSpace R k ℓ f ⊔ shiftedPartialSpace R k ℓ g := by
  rw [shiftedPartialSpace_def, Submodule.span_le]
  rintro _ ⟨α, β, hα, hβ, rfl⟩
  rw [map_add, mul_add]
  exact Submodule.add_mem_sup
    (monomial_mul_hasseDeriv_mem_shiftedPartialSpace f hα hβ)
    (monomial_mul_hasseDeriv_mem_shiftedPartialSpace g hα hβ)

/-- Scalar multiplication shrinks (or preserves) the shifted partial space. -/
theorem shiftedPartialSpace_smul_le (k ℓ : ℕ) (c : R) (f : MvPolynomial σ R) :
    shiftedPartialSpace R k ℓ (c • f) ≤ shiftedPartialSpace R k ℓ f := by
  rw [shiftedPartialSpace_def, Submodule.span_le]
  rintro _ ⟨α, β, hα, hβ, rfl⟩
  rw [map_smul, mul_smul_comm]
  exact Submodule.smul_mem _ c (monomial_mul_hasseDeriv_mem_shiftedPartialSpace f hα hβ)

/-- Scaling by a unit preserves `shiftedPartialSpace`. -/
theorem shiftedPartialSpace_smul_of_isUnit (k ℓ : ℕ) {c : R} (hc : IsUnit c)
    (f : MvPolynomial σ R) :
    shiftedPartialSpace R k ℓ (c • f) = shiftedPartialSpace R k ℓ f := by
  refine le_antisymm (shiftedPartialSpace_smul_le k ℓ c f) ?_
  obtain ⟨u, rfl⟩ := hc
  have h := shiftedPartialSpace_smul_le (R := R) k ℓ (u⁻¹ : Rˣ).1 ((u : R) • f)
  rwa [smul_smul, u.inv_mul, one_smul] at h

/-- Scaling by a nonzero field element preserves `shiftedPartialSpace`. -/
@[simp]
theorem shiftedPartialSpace_smul {F : Type*} [Field F] (k ℓ : ℕ) {c : F} (hc : c ≠ 0)
    (f : MvPolynomial σ F) :
    shiftedPartialSpace F k ℓ (c • f) = shiftedPartialSpace F k ℓ f :=
  shiftedPartialSpace_smul_of_isUnit k ℓ hc.isUnit f

/-- For a finite variable type `σ`, `shiftedPartialSpace R k ℓ f` is spanned by a `Finset`
image. -/
theorem shiftedPartialSpace_eq_span_finset [Fintype σ] [DecidableEq σ] (k ℓ : ℕ)
    (f : MvPolynomial σ R) :
    shiftedPartialSpace R k ℓ f = Submodule.span R
      ((fun p : (σ →₀ ℕ) × (σ →₀ ℕ) ↦
          MvPolynomial.monomial p.2 1 * MvPolynomial.hasseDeriv p.1 f) ''
        (((Finset.univ : Finset σ).finsuppAntidiag k ×ˢ
          ((Finset.range (ℓ + 1)).biUnion ((Finset.univ : Finset σ).finsuppAntidiag ·)) :
            Finset ((σ →₀ ℕ) × (σ →₀ ℕ))) : Set ((σ →₀ ℕ) × (σ →₀ ℕ)))) := by
  classical
  rw [shiftedPartialSpace_def]
  congr 1
  ext q
  simp only [Set.mem_image, Finset.mem_coe, Finset.mem_product, Finset.mem_biUnion,
    Finset.mem_range, Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum, Prod.exists]
  constructor
  · rintro ⟨α, β, hα, hβ, rfl⟩
    refine ⟨α, β, ⟨⟨hα, Finset.subset_univ _⟩, ∑ x : σ, β x, Nat.lt_succ_of_le hβ,
      rfl, Finset.subset_univ _⟩, rfl⟩
  · rintro ⟨α, β, ⟨⟨hα, _⟩, d, hd, hβ, _⟩, rfl⟩
    exact ⟨α, β, hα, hβ ▸ Nat.lt_succ_iff.mp hd, rfl⟩

/-- When `σ` is finite, `shiftedPartialSpace R k ℓ f` is a finite `R`-module. -/
instance finite_shiftedPartialSpace [Finite σ] (k ℓ : ℕ) (f : MvPolynomial σ R) :
    Module.Finite R (shiftedPartialSpace R k ℓ f) := by
  classical
  cases nonempty_fintype σ
  rw [shiftedPartialSpace_eq_span_finset]
  exact Module.Finite.span_of_finite R (Set.Finite.image _ (Finset.finite_toSet _))

/-- Every element of `shiftedPartialSpace R k ℓ f` lies in the span of monomials of degree at
most `ℓ + (f.totalDegree - k)`. -/
theorem shiftedPartialSpace_le_span_degree_le [Fintype σ] [DecidableEq σ] (k ℓ : ℕ)
    (f : MvPolynomial σ R) :
    shiftedPartialSpace R k ℓ f ≤ Submodule.span R
      ((fun δ : σ →₀ ℕ ↦ (MvPolynomial.monomial δ (1 : R))) ''
        (((Finset.range (ℓ + (f.totalDegree - k) + 1)).biUnion
          ((Finset.univ : Finset σ).finsuppAntidiag ·) : Finset (σ →₀ ℕ)) :
            Set (σ →₀ ℕ))) := by
  classical
  rw [shiftedPartialSpace_def, Submodule.span_le]
  rintro _ ⟨α, β, hα, hβ, rfl⟩
  have hdeg : (MvPolynomial.monomial β (1 : R) * MvPolynomial.hasseDeriv α f).totalDegree ≤
      ℓ + (f.totalDegree - k) := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 : (MvPolynomial.monomial β (1 : R)).totalDegree ≤ β.degree := by
      by_cases h0 : (1 : R) = 0
      · simp [h0]
      · rw [MvPolynomial.totalDegree_monomial _ h0, Finsupp.degree_eq_sum,
          Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    have h2 : (MvPolynomial.hasseDeriv α f).totalDegree ≤ f.totalDegree - k := by
      simpa [hα] using MvPolynomial.totalDegree_hasseDeriv_le (R := R) α f
    omega
  rw [SetLike.mem_coe]
  let g := MvPolynomial.monomial β (1 : R) * MvPolynomial.hasseDeriv α f
  have hexp : g = ∑ δ ∈ g.support, g.coeff δ • MvPolynomial.monomial δ (1 : R) := by
    conv_lhs => rw [g.as_sum]
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  change g ∈ _
  rw [hexp]
  refine Submodule.sum_mem _ fun δ hδ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  simp only [Set.mem_image, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_finsuppAntidiag]
  have hδdeg : δ.degree ≤ ℓ + (f.totalDegree - k) := by
    have hle : δ.degree ≤ g.totalDegree := by
      rw [Finsupp.degree_eq_sum]
      have hle' := MvPolynomial.le_totalDegree hδ
      rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hle'
    exact hle.trans hdeg
  exact ⟨δ, ⟨δ.degree, Nat.lt_succ_of_le hδdeg,
    by rw [← Finsupp.degree_eq_sum], Finset.subset_univ _⟩, rfl⟩

end Space

/-! ### 2. Shifted Partial Derivative Dimension `Γ_{k, ℓ}(f)` -/

section Dim

variable (R : Type*) [CommSemiring R] {σ : Type*}

/-- The $(k, \ell)$-shifted partial derivative dimension measure
`Γ_{k, ℓ}(f) = Module.finrank R (shiftedPartialSpace R k ℓ f)`. -/
@[expose] noncomputable def shiftedPartialDim (k ℓ : ℕ) (f : MvPolynomial σ R) : ℕ :=
  Module.finrank R (shiftedPartialSpace R k ℓ f)

/-- Definitional expansion of `shiftedPartialDim`. -/
theorem shiftedPartialDim_def (k ℓ : ℕ) (f : MvPolynomial σ R) :
    shiftedPartialDim R k ℓ f = Module.finrank R (shiftedPartialSpace R k ℓ f) :=
  rfl

variable {R}

/-- `Γ_{k, ℓ}(0) = 0`. -/
@[simp, grind =]
theorem shiftedPartialDim_zero [Nontrivial R] (k ℓ : ℕ) :
    shiftedPartialDim R k ℓ (0 : MvPolynomial σ R) = 0 := by
  rw [shiftedPartialDim_def, shiftedPartialSpace_zero, finrank_bot]

/-- Any polynomial of total degree strictly less than `k` has `Γ_{k, ℓ}(f) = 0`. -/
theorem shiftedPartialDim_eq_zero_of_totalDegree_lt [Nontrivial R] {k ℓ : ℕ}
    {f : MvPolynomial σ R} (hf : f.totalDegree < k) :
    shiftedPartialDim R k ℓ f = 0 := by
  rw [shiftedPartialDim_def, shiftedPartialSpace_eq_bot_of_totalDegree_lt hf, finrank_bot]

end Dim

section FieldDim

variable {F : Type*} [Field F] {σ τ : Type*}

/-- Monotonicity of `Γ_{k, ℓ}(f)` in the shift degree bound `ℓ`. -/
theorem shiftedPartialDim_mono_right [Finite σ] (k : ℕ) {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂)
    (f : MvPolynomial σ F) :
    shiftedPartialDim F k ℓ₁ f ≤ shiftedPartialDim F k ℓ₂ f :=
  Submodule.finrank_mono (shiftedPartialSpace_mono_right k hℓ f)

/-- Scaling by a nonzero field element preserves `Γ_{k, ℓ}(f)`. -/
@[simp]
theorem shiftedPartialDim_smul (k ℓ : ℕ) {c : F} (hc : c ≠ 0) (f : MvPolynomial σ F) :
    shiftedPartialDim F k ℓ (c • f) = shiftedPartialDim F k ℓ f := by
  rw [shiftedPartialDim_def, shiftedPartialSpace_smul k ℓ hc f, shiftedPartialDim_def]

/-- **Subadditivity of `Γ_{k, ℓ}`**: `Γ_{k, ℓ}(f + g) ≤ Γ_{k, ℓ}(f) + Γ_{k, ℓ}(g)`. -/
theorem shiftedPartialDim_add_le [Finite σ] (k ℓ : ℕ) (f g : MvPolynomial σ F) :
    shiftedPartialDim F k ℓ (f + g) ≤ shiftedPartialDim F k ℓ f + shiftedPartialDim F k ℓ g := by
  calc
    shiftedPartialDim F k ℓ (f + g)
      ≤ Module.finrank F (shiftedPartialSpace F k ℓ f ⊔ shiftedPartialSpace F k ℓ g :
          Submodule F (MvPolynomial σ F)) :=
        Submodule.finrank_mono (shiftedPartialSpace_add_le k ℓ f g)
    _ ≤ shiftedPartialDim F k ℓ f + shiftedPartialDim F k ℓ g := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq
          (shiftedPartialSpace F k ℓ f) (shiftedPartialSpace F k ℓ g)
        rw [shiftedPartialDim_def, shiftedPartialDim_def]
        exact Nat.le.intro h.symm |>.trans' le_rfl |> fun _ ↦ by
          have h0 : 0 ≤ Module.finrank F
              ↥(shiftedPartialSpace F k ℓ f ⊓ shiftedPartialSpace F k ℓ g) := Nat.zero_le _
          linarith

/-- Subadditivity of `Γ_{k, ℓ}` over finite sums. -/
theorem shiftedPartialDim_sum_le [Finite σ] {ι : Type*} (s : Finset ι) (k ℓ : ℕ)
    (f : ι → MvPolynomial σ F) :
    shiftedPartialDim F k ℓ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, shiftedPartialDim F k ℓ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (shiftedPartialDim_add_le k ℓ _ _).trans (Nat.add_le_add_left ih _)

/-- Cardinality of the bounded-degree monomial set `|δ| ≤ d` over a finite variable type `σ`
of cardinality `n` equals `Nat.choose (n + d) n`. -/
theorem card_biUnion_finsuppAntidiag [Fintype σ] [DecidableEq σ] (d : ℕ) :
    ((Finset.range (d + 1)).biUnion ((Finset.univ : Finset σ).finsuppAntidiag ·)).card =
      Nat.choose (Fintype.card σ + d) (Fintype.card σ) := by
  rw [Finset.card_biUnion]
  · simp only [Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ]
    rw [Nat.sum_range_multichoose, add_comm d (Fintype.card σ)]
  · intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun s ha hb ↦ hab ?_
    rw [Finset.mem_finsuppAntidiag] at ha hb
    exact ha.1.symm.trans hb.1

/-- Ambient dimension upper bound in terms of bounded-degree monomials:
`Γ_{k, ℓ}(f) ≤ Nat.choose (|σ| + ℓ + (f.totalDegree - k)) |σ|`. -/
theorem shiftedPartialDim_le_card_monomials [Fintype σ] (k ℓ : ℕ) (f : MvPolynomial σ F) :
    shiftedPartialDim F k ℓ f ≤
      Nat.choose (Fintype.card σ + (ℓ + (f.totalDegree - k))) (Fintype.card σ) := by
  classical
  let S : Finset (MvPolynomial σ F) :=
    ((Finset.range (ℓ + (f.totalDegree - k) + 1)).biUnion
      ((Finset.univ : Finset σ).finsuppAntidiag ·)).image
      fun δ : σ →₀ ℕ ↦ MvPolynomial.monomial δ (1 : F)
  have hle : shiftedPartialSpace F k ℓ f ≤ Submodule.span F (S : Set (MvPolynomial σ F)) := by
    simpa [S, Finset.coe_image] using shiftedPartialSpace_le_span_degree_le k ℓ f
  have hfin : Module.Finite F (Submodule.span F (S : Set (MvPolynomial σ F))) :=
    Module.Finite.span_of_finite F S.finite_toSet
  calc
    shiftedPartialDim F k ℓ f
      ≤ Module.finrank F (Submodule.span F (S : Set (MvPolynomial σ F))) :=
        Submodule.finrank_mono hle
    _ ≤ S.card := by
        simpa using finrank_span_le_card (R := F) (S : Set (MvPolynomial σ F))
    _ ≤ ((Finset.range (ℓ + (f.totalDegree - k) + 1)).biUnion
          ((Finset.univ : Finset σ).finsuppAntidiag ·)).card := Finset.card_image_le
    _ = Nat.choose (Fintype.card σ + (ℓ + (f.totalDegree - k))) (Fintype.card σ) :=
        card_biUnion_finsuppAntidiag _

/-- Generator-count upper bound `Γ_{k, ℓ}(f) ≤ choose (|σ| + k) |σ| * choose (|σ| + ℓ) |σ|`. -/
theorem shiftedPartialDim_le_choose_mul_choose [Fintype σ] (k ℓ : ℕ) (f : MvPolynomial σ F) :
    shiftedPartialDim F k ℓ f ≤
      Nat.choose (Fintype.card σ + k) (Fintype.card σ) *
        Nat.choose (Fintype.card σ + ℓ) (Fintype.card σ) := by
  classical
  let A : Finset (σ →₀ ℕ) := (Finset.univ : Finset σ).finsuppAntidiag k
  let B : Finset (σ →₀ ℕ) :=
    (Finset.range (ℓ + 1)).biUnion ((Finset.univ : Finset σ).finsuppAntidiag ·)
  let G : Finset (MvPolynomial σ F) :=
    (A ×ˢ B).image fun p : (σ →₀ ℕ) × (σ →₀ ℕ) ↦
      MvPolynomial.monomial p.2 1 * MvPolynomial.hasseDeriv p.1 f
  have hsp : shiftedPartialSpace F k ℓ f = Submodule.span F (G : Set (MvPolynomial σ F)) := by
    simpa [G, A, B, Finset.coe_image] using shiftedPartialSpace_eq_span_finset k ℓ f
  calc
    shiftedPartialDim F k ℓ f
      = Module.finrank F (Submodule.span F (G : Set (MvPolynomial σ F))) := by
        rw [shiftedPartialDim_def, hsp]
    _ ≤ G.card := by
        simpa using finrank_span_le_card (R := F) (G : Set (MvPolynomial σ F))
    _ ≤ (A ×ˢ B).card := Finset.card_image_le
    _ = A.card * B.card := Finset.card_product A B
    _ ≤ Nat.choose (Fintype.card σ + k) (Fintype.card σ) *
          Nat.choose (Fintype.card σ + ℓ) (Fintype.card σ) := by
        refine Nat.mul_le_mul ?_ (card_biUnion_finsuppAntidiag ℓ).le
        have hA : A.card = Nat.multichoose (Fintype.card σ) k := by
          simp [A, Finset.card_finsuppAntidiag_nat_eq_multichoose]
        rw [hA, Nat.multichoose_eq]
        by_cases hs : Fintype.card σ = 0
        · cases k with
          | zero => simp [hs]
          | succ k' => simp [hs]
        · cases hk : k with
          | zero => simp
          | succ k' =>
            have h1 : Nat.choose (Fintype.card σ + (k' + 1) - 1) (k' + 1) ≤
                Nat.choose (Fintype.card σ + (k' + 1)) (k' + 1) :=
              Nat.choose_le_choose (k' + 1) (by omega)
            rw [Nat.choose_symm_add, add_comm (Fintype.card σ) (k' + 1)]
            simpa [add_comm] using h1

end FieldDim

/-! ### 3. Variable Renaming and `GL_σ(F)` Invariance -/

section Invariance

variable {F : Type*} [Field F] {σ τ : Type*}

private lemma hasseDeriv_rename_mapDomain {R : Type*} [CommSemiring R]
    (e : σ → τ) (he : Function.Injective e) (α : σ →₀ ℕ) (f : MvPolynomial σ R) :
    MvPolynomial.hasseDeriv (α.mapDomain e) (MvPolynomial.rename e f) =
      MvPolynomial.rename e (MvPolynomial.hasseDeriv α f) := by
  classical
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | monomial m a =>
    have hsub : Finsupp.mapDomain e m - Finsupp.mapDomain e α = Finsupp.mapDomain e (m - α) := by
      ext y
      by_cases hy : ∃ x, e x = y
      · obtain ⟨x, rfl⟩ := hy
        simp [Finsupp.mapDomain_apply_of_injective he]
      · simp [Finsupp.mapDomain_of_notMem_range _ y hy]
    rw [MvPolynomial.rename_monomial, MvPolynomial.hasseDeriv_monomial,
      MvPolynomial.hasseDeriv_monomial, MvPolynomial.rename_monomial, hsub]
    congr 3
    rw [Finsupp.prod_mapDomain_index_inj he]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp only
    rw [Finsupp.mapDomain_apply_of_injective he]

private lemma degree_mapDomain_eq {e : σ → τ} (α : σ →₀ ℕ) :
    (α.mapDomain e).degree = α.degree := by
  simp

/-- Injective variable renaming does not decrease `Γ_{k, ℓ}(f)`. -/
theorem shiftedPartialDim_rename_le [Finite τ] {e : σ → τ} (he : Function.Injective e)
    (k ℓ : ℕ) (f : MvPolynomial σ F) :
    shiftedPartialDim F k ℓ f ≤ shiftedPartialDim F k ℓ (MvPolynomial.rename e f) := by
  classical
  have hinj :
      Function.Injective (MvPolynomial.rename e : MvPolynomial σ F →ₐ[F] MvPolynomial τ F) :=
    MvPolynomial.rename_injective e he
  let T : MvPolynomial σ F →ₗ[F] MvPolynomial τ F := (MvPolynomial.rename e).toLinearMap
  have hTinj : Function.Injective T := hinj
  have hmap : Submodule.map T (shiftedPartialSpace F k ℓ f) ≤
      shiftedPartialSpace F k ℓ (MvPolynomial.rename e f) := by
    rw [shiftedPartialSpace_def, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨α, β, hα, hβ, rfl⟩, rfl⟩
    change MvPolynomial.rename e (MvPolynomial.monomial β 1 * MvPolynomial.hasseDeriv α f) ∈ _
    rw [map_mul, MvPolynomial.rename_monomial, ← hasseDeriv_rename_mapDomain e he α f]
    exact monomial_mul_hasseDeriv_mem_shiftedPartialSpace (MvPolynomial.rename e f)
      (by rw [degree_mapDomain_eq, hα]) (by rw [degree_mapDomain_eq]; exact hβ)
  calc
    shiftedPartialDim F k ℓ f
      = Module.finrank F (Submodule.map T (shiftedPartialSpace F k ℓ f)) :=
        (Submodule.equivMapOfInjective T hTinj (shiftedPartialSpace F k ℓ f)).finrank_eq
    _ ≤ shiftedPartialDim F k ℓ (MvPolynomial.rename e f) := Submodule.finrank_mono hmap

/-- Bijective variable renaming preserves `Γ_{k, ℓ}(f)`. -/
theorem shiftedPartialDim_rename_equiv [Finite σ] [Finite τ] (e : σ ≃ τ)
    (k ℓ : ℕ) (f : MvPolynomial σ F) :
    shiftedPartialDim F k ℓ (MvPolynomial.rename e f) = shiftedPartialDim F k ℓ f := by
  refine le_antisymm ?_ (shiftedPartialDim_rename_le e.injective k ℓ f)
  have hle := shiftedPartialDim_rename_le e.symm.injective k ℓ (MvPolynomial.rename e f)
  rwa [MvPolynomial.rename_rename, e.symm_comp_self, MvPolynomial.rename_id] at hle

section LinearChange

variable [Fintype σ]

/-- The `F`-algebra endomorphism `x_i ↦ ∑ j, A_{ij} x_j` on `MvPolynomial σ F` induced by a
matrix `A : Matrix σ σ F`. -/
@[expose] noncomputable def mvLinearAlgHom (A : Matrix σ σ F) :
    MvPolynomial σ F →ₐ[F] MvPolynomial σ F :=
  MvPolynomial.aeval fun i ↦ ∑ j : σ, MvPolynomial.C (A i j) * MvPolynomial.X j

@[simp, grind =]
theorem mvLinearAlgHom_X (A : Matrix σ σ F) (i : σ) :
    mvLinearAlgHom A (MvPolynomial.X i) = ∑ j : σ, MvPolynomial.C (A i j) * MvPolynomial.X j :=
  MvPolynomial.aeval_X _ i

theorem mvLinearAlgHom_C (A : Matrix σ σ F) (c : F) :
    mvLinearAlgHom A (MvPolynomial.C c) = MvPolynomial.C c :=
  AlgHom.commutes _ c

@[simp]
theorem mvLinearAlgHom_one [DecidableEq σ] :
    mvLinearAlgHom (1 : Matrix σ σ F) = AlgHom.id F (MvPolynomial σ F) := by
  ext i
  simp [Matrix.one_apply]

theorem mvLinearAlgHom_comp (A B : Matrix σ σ F) :
    (mvLinearAlgHom A).comp (mvLinearAlgHom B) = mvLinearAlgHom (B * A) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.coe_comp, Function.comp_apply, mvLinearAlgHom_X, map_sum, map_mul,
    mvLinearAlgHom_C]
  simp_rw [Finset.mul_sum, ← mul_assoc, ← MvPolynomial.C_mul]
  refine Eq.trans Finset.sum_comm ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_apply, map_sum]
  simp only [MvPolynomial.C_mul, mul_assoc]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- The `F`-algebra automorphism `MvPolynomial σ F ≃ₐ[F] MvPolynomial σ F` induced by an
invertible matrix `M : (Matrix σ σ F)ˣ` (`GL_σ(F)`). -/
@[expose] noncomputable def mvLinearEquiv [DecidableEq σ] (M : (Matrix σ σ F)ˣ) :
    MvPolynomial σ F ≃ₐ[F] MvPolynomial σ F :=
  AlgEquiv.ofAlgHom (mvLinearAlgHom M.1) (mvLinearAlgHom M⁻¹.1)
    (by rw [mvLinearAlgHom_comp, M.inv_mul, mvLinearAlgHom_one])
    (by rw [mvLinearAlgHom_comp, M.mul_inv, mvLinearAlgHom_one])

@[simp]
theorem mvLinearEquiv_apply [DecidableEq σ] (M : (Matrix σ σ F)ˣ) (f : MvPolynomial σ F) :
    mvLinearEquiv M f = mvLinearAlgHom M.1 f := rfl

@[simp]
theorem mvLinearEquiv_symm [DecidableEq σ] (M : (Matrix σ σ F)ˣ) :
    (mvLinearEquiv M).symm = mvLinearEquiv M⁻¹ := rfl

omit [Fintype σ] in
private lemma totalDegree_finset_prod_le {R : Type*} [CommSemiring R] {ι : Type*}
    (t : Finset ι) (g : ι → MvPolynomial σ R) :
    (∏ i ∈ t, g i).totalDegree ≤ ∑ i ∈ t, (g i).totalDegree := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

omit [Fintype σ] in
private lemma totalDegree_finset_sum_le {R : Type*} [CommSemiring R] {ι : Type*}
    (t : Finset ι) (g : ι → MvPolynomial σ R) :
    (∑ i ∈ t, g i).totalDegree ≤ t.sup fun i ↦ (g i).totalDegree := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max le_rfl ih)

private lemma mvLinearAlgHom_totalDegree_le (A : Matrix σ σ F) (f : MvPolynomial σ F) :
    (mvLinearAlgHom A f).totalDegree ≤ f.totalDegree := by
  classical
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun m hm ↦ ?_
  have hf_sum : mvLinearAlgHom A f =
      ∑ s ∈ f.support, MvPolynomial.C (f.coeff s) *
        s.prod fun i e ↦ (∑ j : σ, MvPolynomial.C (A i j) * MvPolynomial.X j) ^ e := by
    conv_lhs => rw [f.as_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [MvPolynomial.monomial_eq, map_mul, mvLinearAlgHom_C,
      Finsupp.prod, Finsupp.prod, map_prod]
    refine congrArg (_ * ·) (Finset.prod_congr rfl fun i _ ↦ ?_)
    rw [map_pow, mvLinearAlgHom_X]
  rw [hf_sum] at hm
  obtain ⟨s, hs, hms⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  have hdeg_term : (MvPolynomial.C (f.coeff s) *
      s.prod fun i e ↦ (∑ j : σ, MvPolynomial.C (A i j) * MvPolynomial.X j) ^ e).totalDegree ≤
      f.totalDegree := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add, Finsupp.prod]
    refine (totalDegree_finset_prod_le s.support _).trans ?_
    calc
      ∑ i ∈ s.support,
          ((∑ j : σ, MvPolynomial.C (A i j) * MvPolynomial.X j) ^ s i).totalDegree
        ≤ ∑ i ∈ s.support, s i * 1 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          refine (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ?_)
          refine (totalDegree_finset_sum_le Finset.univ _).trans (Finset.sup_le fun j _ ↦ ?_)
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_C, zero_add]
          exact (MvPolynomial.totalDegree_X (R := F) j).le
      _ = s.sum fun _ e ↦ e := by simp [Finsupp.sum]
      _ ≤ f.totalDegree := MvPolynomial.le_totalDegree hs
  exact (MvPolynomial.le_totalDegree hms).trans hdeg_term

omit [Fintype σ] in
private lemma isHomogeneous_finset_prod {R : Type*} [CommSemiring R] {ι : Type*}
    (t : Finset ι) (g : ι → MvPolynomial σ R) (d : ι → ℕ)
    (hg : ∀ i ∈ t, (g i).IsHomogeneous (d i)) :
    (∏ i ∈ t, g i).IsHomogeneous (∑ i ∈ t, d i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [MvPolynomial.isHomogeneous_one]
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

omit [Fintype σ] in
private lemma isHomogeneous_finset_sum {R : Type*} [CommSemiring R] {ι : Type*}
    (t : Finset ι) (g : ι → MvPolynomial σ R) (d : ℕ)
    (hg : ∀ i ∈ t, (g i).IsHomogeneous d) :
    (∑ i ∈ t, g i).IsHomogeneous d := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [MvPolynomial.isHomogeneous_zero]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma hasseDeriv_mvLinearAlgHom_mem_span (A : Matrix σ σ F) (f : MvPolynomial σ F)
    (α : σ →₀ ℕ) :
    MvPolynomial.hasseDeriv α (mvLinearAlgHom A f) ∈
      Submodule.span F
        ((fun γ ↦ mvLinearAlgHom A (MvPolynomial.hasseDeriv γ f)) ''
          { γ : σ →₀ ℕ | γ.degree = α.degree }) := by
  classical
  let Ψcoeff : MvPolynomial σ F →+* MvPolynomial σ (MvPolynomial σ F) :=
    MvPolynomial.C.comp (mvLinearAlgHom A).toRingHom
  let Ψhom : MvPolynomial σ (MvPolynomial σ F) →+* MvPolynomial σ (MvPolynomial σ F) :=
    MvPolynomial.eval₂Hom Ψcoeff
      (fun i ↦ ∑ j : σ, MvPolynomial.C (MvPolynomial.C (A i j)) * MvPolynomial.X j)
  have hcomp :
      Ψhom.comp ((MvPolynomial.taylor (MvPolynomial.X : σ → MvPolynomial σ F)).toRingHom.comp
        (MvPolynomial.map (MvPolynomial.C : F →+* MvPolynomial σ F))) =
      ((MvPolynomial.taylor (MvPolynomial.X : σ → MvPolynomial σ F)).toRingHom.comp
        (MvPolynomial.map (MvPolynomial.C : F →+* MvPolynomial σ F))).comp
          (mvLinearAlgHom A).toRingHom := by
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro c
      simp [Ψhom, Ψcoeff]
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.map_X, MvPolynomial.taylor_X, MvPolynomial.taylor_C, map_add,
        Ψhom, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, Ψcoeff, mvLinearAlgHom_X,
        map_sum, map_mul, MvPolynomial.map_C]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
  have hjet := RingHom.congr_fun hcomp f
  have hcoeff : MvPolynomial.hasseDeriv α (mvLinearAlgHom A f) =
      (Ψhom (MvPolynomial.taylor (MvPolynomial.X : σ → MvPolynomial σ F)
        (MvPolynomial.map MvPolynomial.C f))).coeff α := by
    have := congrArg (fun p : MvPolynomial σ (MvPolynomial σ F) ↦ p.coeff α) hjet
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.coeff_taylor_X_map_C] at this
    exact this.symm
  rw [hcoeff]
  let P : MvPolynomial σ (MvPolynomial σ F) :=
    MvPolynomial.taylor (MvPolynomial.X : σ → MvPolynomial σ F)
      (MvPolynomial.map MvPolynomial.C f)
  rw [show Ψhom P = Ψhom (∑ γ ∈ P.support, MvPolynomial.monomial γ (P.coeff γ)) from
      congrArg Ψhom P.as_sum,
    map_sum, MvPolynomial.coeff_sum]
  refine Submodule.sum_mem _ fun γ _ ↦ ?_
  have hPγ : P.coeff γ = MvPolynomial.hasseDeriv γ f :=
    MvPolynomial.coeff_taylor_X_map_C γ f
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C, hPγ]
  dsimp only [Ψcoeff]
  rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.coeff_C_mul]
  let Yγ : MvPolynomial σ (MvPolynomial σ F) :=
    Ψhom (Finsupp.prod γ fun i e ↦ MvPolynomial.X i ^ e)
  have hhomog : Yγ.IsHomogeneous γ.degree := by
    dsimp [Yγ]
    rw [Finsupp.prod, map_prod]
    change (∏ i ∈ γ.support, Ψhom (MvPolynomial.X i ^ γ i)).IsHomogeneous (∑ i ∈ γ.support, γ i)
    refine isHomogeneous_finset_prod γ.support
      (fun i ↦ Ψhom (MvPolynomial.X i ^ γ i)) (fun i ↦ γ i) fun i _ ↦ ?_
    rw [map_pow]
    have h1 : (Ψhom (MvPolynomial.X i)).IsHomogeneous 1 := by
      simp only [Ψhom, MvPolynomial.eval₂Hom_X']
      refine isHomogeneous_finset_sum Finset.univ _ 1 fun j _ ↦ ?_
      simpa using
        (MvPolynomial.isHomogeneous_C (σ := σ) (R := MvPolynomial σ F)
          (MvPolynomial.C (A i j))).mul (MvPolynomial.isHomogeneous_X (MvPolynomial σ F) j)
    simpa using h1.pow (γ i)
  let Yγ0 : MvPolynomial σ F :=
    Finsupp.prod γ fun i e ↦ (∑ j : σ, MvPolynomial.C (A i j) * MvPolynomial.X j) ^ e
  have hYγ : Yγ = MvPolynomial.map MvPolynomial.C Yγ0 := by
    dsimp [Yγ, Yγ0]
    rw [Finsupp.prod, Finsupp.prod, map_prod, map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_pow, map_pow, MvPolynomial.eval₂Hom_X', map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  have hc : Yγ.coeff α = MvPolynomial.C (Yγ0.coeff α) := by rw [hYγ, MvPolynomial.coeff_map]
  by_cases hdeg : γ.degree = α.degree
  · rw [hc, mul_comm, ← MvPolynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, hdeg, rfl⟩)
  · have hzero : Yγ.coeff α = 0 := by
      by_contra hne
      have hw : Finsupp.weight (1 : σ → ℕ) α = α.degree := by
        simp [Finsupp.weight_apply, Finsupp.sum]; rfl
      exact hdeg ((hhomog hne).symm.trans hw)
    rw [hzero, mul_zero]
    exact Submodule.zero_mem _

/-- **$\mathrm{GL}_\sigma(F)$-invariance of `Γ_{k, ℓ}`**: invertible linear changes of variables
preserve `shiftedPartialDim F k ℓ f` in every characteristic. -/
theorem shiftedPartialDim_mvLinearEquiv [DecidableEq σ] (M : (Matrix σ σ F)ˣ) (k ℓ : ℕ)
    (f : MvPolynomial σ F) :
    shiftedPartialDim F k ℓ (mvLinearEquiv M f) = shiftedPartialDim F k ℓ f := by
  suffices h : ∀ (N : (Matrix σ σ F)ˣ) (g : MvPolynomial σ F),
      shiftedPartialDim F k ℓ (mvLinearEquiv N g) ≤ shiftedPartialDim F k ℓ g by
    refine le_antisymm (h M f) ?_
    have h' := h M⁻¹ (mvLinearEquiv M f)
    rwa [← mvLinearEquiv_symm, (mvLinearEquiv M).symm_apply_apply] at h'
  intro N g
  let T : MvPolynomial σ F →ₗ[F] MvPolynomial σ F := (mvLinearEquiv N).toLinearMap
  have hinj : Function.Injective T := (mvLinearEquiv N).injective
  have hsub : shiftedPartialSpace F k ℓ (mvLinearEquiv N g) ≤
      Submodule.map T (shiftedPartialSpace F k ℓ g) := by
    rw [shiftedPartialSpace_def, Submodule.span_le]
    rintro _ ⟨α, β, hα, hβ, rfl⟩
    have hmem := hasseDeriv_mvLinearAlgHom_mem_span N.1 g α
    rw [hα] at hmem
    refine Submodule.span_induction (p := fun h _ ↦
      MvPolynomial.monomial β (1 : F) * h ∈ Submodule.map T (shiftedPartialSpace F k ℓ g))
      ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨γ, hγ, rfl⟩
      let q : MvPolynomial σ F := mvLinearAlgHom N⁻¹.1 (MvPolynomial.monomial β 1)
      have hTq : (mvLinearEquiv N) q = MvPolynomial.monomial β 1 :=
        (mvLinearEquiv N).apply_symm_apply _
      change MvPolynomial.monomial β (1 : F) *
          (mvLinearEquiv N) (MvPolynomial.hasseDeriv γ g) ∈ _
      rw [← hTq, ← map_mul (mvLinearEquiv N)]
      refine Submodule.mem_map_of_mem ?_
      have hqdeg : q.totalDegree ≤ ℓ := by
        refine (mvLinearAlgHom_totalDegree_le N⁻¹.1 _).trans ?_
        have h1 : (MvPolynomial.monomial β (1 : F)).totalDegree = β.degree := by
          rw [MvPolynomial.totalDegree_monomial _ one_ne_zero]; rfl
        exact h1.symm ▸ hβ
      have hqsum : q = ∑ δ ∈ q.support, q.coeff δ • MvPolynomial.monomial δ 1 := by
        conv_lhs => rw [q.as_sum]
        refine Finset.sum_congr rfl fun δ _ ↦ ?_
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hqsum, Finset.sum_mul]
      refine Submodule.sum_mem _ fun δ hδ ↦ ?_
      rw [smul_mul_assoc]
      refine Submodule.smul_mem _ _ (monomial_mul_hasseDeriv_mem_shiftedPartialSpace g hγ ?_)
      have hle : (δ.sum fun _ e ↦ e) ≤ q.totalDegree := MvPolynomial.le_totalDegree hδ
      exact hle.trans hqdeg
    · simp
    · intro u v _ _ hu hv
      rw [mul_add]
      exact Submodule.add_mem _ hu hv
    · intro c u _ hu
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ c hu
  calc
    shiftedPartialDim F k ℓ (mvLinearEquiv N g)
      ≤ Module.finrank F (Submodule.map T (shiftedPartialSpace F k ℓ g)) :=
        Submodule.finrank_mono hsub
    _ = shiftedPartialDim F k ℓ g :=
        (Submodule.equivMapOfInjective T hinj (shiftedPartialSpace F k ℓ g)).finrank_eq.symm

end LinearChange

end Invariance

/-! ### 4. Border Approximation and Zariski Semicontinuity -/

section BorderSemicontinuity

private lemma hasseDeriv_map_ringHom {K L : Type*} [CommRing K] [CommRing L]
    (φ : K →+* L) {σ : Type*} (α d : σ →₀ ℕ) (P : MvPolynomial σ K) :
    (MvPolynomial.hasseDeriv α (MvPolynomial.map φ P)).coeff d =
      φ ((MvPolynomial.hasseDeriv α P).coeff d) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
  | monomial m a =>
    rw [MvPolynomial.map_monomial, MvPolynomial.hasseDeriv_monomial,
      MvPolynomial.hasseDeriv_monomial, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_monomial]
    split_ifs
    · rw [map_mul, map_natCast]
    · simp

private lemma map_hasseDeriv {K L : Type*} [CommRing K] [CommRing L]
    (φ : K →+* L) {σ : Type*} (α : σ →₀ ℕ) (P : MvPolynomial σ K) :
    MvPolynomial.map φ (MvPolynomial.hasseDeriv α P) =
      MvPolynomial.hasseDeriv α (MvPolynomial.map φ P) := by
  ext d
  rw [MvPolynomial.coeff_map, hasseDeriv_map_ringHom]

private lemma hasseDeriv_coeff_eq_sum {R : Type*} [CommRing R] {σ : Type*} [DecidableEq σ]
    (α d : σ →₀ ℕ) (f : MvPolynomial σ R) :
    (MvPolynomial.hasseDeriv α f).coeff d =
      ∑ m ∈ f.support, (if m - α = d then
        ((α.prod fun j k ↦ (m j).choose k : ℕ) : R) * f.coeff m else 0) := by
  conv_lhs => rw [f.as_sum, map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MvPolynomial.hasseDeriv_monomial, MvPolynomial.coeff_monomial]

/-- `hasseDeriv α` preserves Laurent-series border approximation (`Approximates`). -/
theorem hasseDeriv_approximates {K : Type*} [CommRing K] {σ : Type*}
    (α : σ →₀ ℕ) {Q : MvPolynomial σ K⸨X⸩} {P : MvPolynomial σ K}
    (h : Approximates Q P) :
    Approximates (MvPolynomial.hasseDeriv α Q) (MvPolynomial.hasseDeriv α P) := by
  classical
  intro d i hi
  have hQ_coeff := hasseDeriv_coeff_eq_sum α d Q
  have hP_coeff := hasseDeriv_coeff_eq_sum α d P
  rw [hQ_coeff, HahnSeries.coeff_sum]
  have hnat_mul : ∀ (n : ℕ) (a : K⸨X⸩) (j : ℤ),
      ((n : K⸨X⸩) * a).coeff j = (n : K) * a.coeff j := by
    intro n a j
    rw [← nsmul_eq_mul, HahnSeries.coeff_nsmul, Pi.smul_apply, nsmul_eq_mul]
  have hsum_Q : ∑ m ∈ Q.support, (if m - α = d then
      ((α.prod fun j k ↦ (m j).choose k : ℕ) : K⸨X⸩) * Q.coeff m else 0).coeff i =
      ∑ m ∈ Q.support, if m - α = d then
        ((α.prod fun j k ↦ (m j).choose k : ℕ) : K) * (if i = 0 then P.coeff m else 0) else 0 := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : m - α = d
    · simp only [hm, ↓reduceIte, hnat_mul, h m i hi]
    · simp [hm]
  rw [hsum_Q]
  split_ifs with hi0
  · rw [hP_coeff]
    have hsub : ∀ (A B : Finset (σ →₀ ℕ)) (g : (σ →₀ ℕ) → K),
        (∀ m, m ∉ A → g m = 0) → (∀ m, m ∉ B → g m = 0) →
        ∑ m ∈ A, g m = ∑ m ∈ B, g m := by
      intro A B g hA hB
      rw [Finset.sum_subset (Finset.subset_union_left (s₁ := A) (s₂ := B))
          (fun m _ hm ↦ hA m hm),
        Finset.sum_subset (Finset.subset_union_right (s₁ := A) (s₂ := B))
          (fun m _ hm ↦ hB m hm)]
    refine hsub Q.support P.support (fun m ↦ if m - α = d then
        ((α.prod fun j k ↦ (m j).choose k : ℕ) : K) * P.coeff m else 0) ?_ ?_
    · intro m hm
      have hQ0 : (Q.coeff m).coeff 0 = 0 := by
        rw [MvPolynomial.notMem_support_iff.mp hm]; simp
      have hP0 := h m 0 le_rfl
      simp only [hQ0, ↓reduceIte] at hP0
      simp [← hP0]
    · intro m hm
      simp [MvPolynomial.notMem_support_iff.mp hm]
  · simp [mul_zero]

private lemma monomial_mul_approximates {K : Type*} [CommRing K] {σ : Type*}
    (β : σ →₀ ℕ) {Q : MvPolynomial σ K⸨X⸩} {P : MvPolynomial σ K}
    (h : Approximates Q P) :
    Approximates (MvPolynomial.monomial β 1 * Q) (MvPolynomial.monomial β 1 * P) := by
  classical
  have h1 :
      Approximates (MvPolynomial.monomial β (1 : K⸨X⸩)) (MvPolynomial.monomial β (1 : K)) := by
    have := approximates_map_C (MvPolynomial.monomial β (1 : K))
    simpa [MvPolynomial.map_monomial] using this
  exact approximates_mul h1 h

/-- **$\varepsilon$-adic border semicontinuity of $\Gamma_{k, \ell}$**: if `Q ∈ K⸨X⸩[σ]`
approximates `P ∈ K[σ]` in the Laurent-series border sense (`Approximates Q P`), then
`shiftedPartialDim K k ℓ P ≤ shiftedPartialDim K⸨X⸩ k ℓ Q`. -/
theorem Approximates.shiftedPartialDim_le {K : Type*} [Field K] {σ : Type*} [Finite σ]
    (k ℓ : ℕ) {Q : MvPolynomial σ K⸨X⸩} {P : MvPolynomial σ K}
    (hQP : Approximates Q P) :
    shiftedPartialDim K k ℓ P ≤ shiftedPartialDim K⸨X⸩ k ℓ Q := by
  classical
  cases nonempty_fintype σ
  let genIdx :=
    (Finset.univ : Finset σ).finsuppAntidiag k ×ˢ
      ((Finset.range (ℓ + 1)).biUnion ((Finset.univ : Finset σ).finsuppAntidiag ·))
  let vP : genIdx → MvPolynomial σ K := fun p ↦
    MvPolynomial.monomial p.1.2 1 * MvPolynomial.hasseDeriv p.1.1 P
  let vQ : genIdx → MvPolynomial σ K⸨X⸩ := fun p ↦
    MvPolynomial.monomial p.1.2 1 * MvPolynomial.hasseDeriv p.1.1 Q
  have hvP_span : Submodule.span K (Set.range vP) = shiftedPartialSpace K k ℓ P := by
    rw [shiftedPartialSpace_eq_span_finset]
    congr 1
    ext x
    simp [vP, genIdx]
  let eIdx := Fintype.equivFin genIdx
  obtain ⟨r, a, _, hspan_sub, hind_sub⟩ :=
    Submodule.exists_linearIndependent_fin_comp K (vP ∘ eIdx.symm)
  have hfin_eq : shiftedPartialDim K k ℓ P = r := by
    have hsp : Submodule.span K (Set.range ((vP ∘ eIdx.symm) ∘ a)) =
        shiftedPartialSpace K k ℓ P := by
      rw [hspan_sub, Set.range_comp, eIdx.symm.range_eq_univ, Set.image_univ, hvP_span]
    rw [shiftedPartialDim_def, ← hsp]
    have hb := Module.Basis.span hind_sub
    exact (Module.finrank_eq_card_basis hb).trans (Fintype.card_fin r)
  let uP : Fin r → MvPolynomial σ K := vP ∘ eIdx.symm ∘ a
  let wQ : Fin r → MvPolynomial σ K⸨X⸩ := vQ ∘ eIdx.symm ∘ a
  have hwQ_mem : ∀ j : Fin r, wQ j ∈ shiftedPartialSpace K⸨X⸩ k ℓ Q := by
    intro j
    let p := eIdx.symm (a j)
    have hp := p.2
    simp only [genIdx, Finset.mem_product, Finset.mem_finsuppAntidiag, Finset.mem_biUnion,
      Finset.mem_range] at hp
    have hα : p.1.1.degree = k := by
      rw [Finsupp.degree_eq_sum]
      exact hp.1.1
    obtain ⟨d, hd, hβeq, _⟩ := hp.2
    have hβ : p.1.2.degree ≤ ℓ := by
      rw [Finsupp.degree_eq_sum, hβeq]
      exact Nat.lt_succ_iff.mp hd
    exact monomial_mul_hasseDeriv_mem_shiftedPartialSpace Q hα hβ
  have hwQ_approx : ∀ j : Fin r, Approximates (wQ j) (uP j) := fun j ↦
    monomial_mul_approximates _ (hasseDeriv_approximates _ hQP)
  have hind_Q : LinearIndependent K⸨X⸩ wQ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    push Not at hne
    obtain ⟨j₀, hj₀⟩ := hne
    let S : Finset (Fin r) := Finset.univ.filter fun j ↦ c j ≠ 0
    have hS : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
    let S_ord := S.image fun j ↦ (c j).order
    let m : ℤ := S_ord.min' (hS.image _)
    have hm_le : ∀ j ∈ S, m ≤ (c j).order := fun j hj ↦
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ hj)
    obtain ⟨j₁, hj₁S, hj₁m⟩ : ∃ j₁ ∈ S, (c j₁).order = m := by
      obtain ⟨j₁, hj₁S, hj₁⟩ := Finset.mem_image.mp (Finset.min'_mem S_ord (hS.image _))
      exact ⟨j₁, hj₁S, hj₁⟩
    let t : K⸨X⸩ := HahnSeries.single (-m) (1 : K)
    let μ : Fin r → K⸨X⸩ := fun j ↦ t * c j
    have hμ_nonneg : ∀ j (i : ℤ), i < 0 → (μ j).coeff i = 0 := by
      intro j i hi
      by_cases hcj : c j = 0
      · simp [μ, hcj]
      · have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcj⟩
        have hm := hm_le j hmem
        have hi_eq : i = (i + m) + (-m) := by omega
        rw [show μ j = t * c j from rfl, hi_eq, HahnSeries.coeff_single_mul_add, one_mul]
        exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
    have hμ_j1_ne : (μ j₁).coeff 0 ≠ 0 := by
      have hj1_ne : c j₁ ≠ 0 := (Finset.mem_filter.mp hj₁S).2
      have h0_eq : (0 : ℤ) = m + (-m) := by omega
      rw [show μ j₁ = t * c j₁ from rfl, h0_eq, HahnSeries.coeff_single_mul_add, one_mul, ← hj₁m,
        ← HahnSeries.leadingCoeff_eq]
      exact HahnSeries.leadingCoeff_ne_zero.mpr hj1_ne
    have hrel_t : ∑ j : Fin r, μ j • wQ j = 0 := by
      calc
        ∑ j : Fin r, μ j • wQ j
          = ∑ j : Fin r, (t * c j) • wQ j := rfl
        _ = t • ∑ j : Fin r, c j • wQ j := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]
        _ = 0 := by rw [hc, smul_zero]
    have hrel_P : ∑ j : Fin r, (μ j).coeff 0 • uP j = 0 := by
      ext d
      have hcoeff0 : ((∑ j : Fin r, μ j • wQ j).coeff d).coeff 0 = 0 := by
        rw [hrel_t]; simp
      rw [MvPolynomial.coeff_sum, HahnSeries.coeff_sum] at hcoeff0
      rw [MvPolynomial.coeff_sum, show (0 : MvPolynomial σ K).coeff d = 0 from rfl, ← hcoeff0]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, smul_eq_mul, smul_eq_mul]
      have hmul0 : ((μ j) * (wQ j).coeff d).coeff 0 = (μ j).coeff 0 * (uP j).coeff d := by
        have h_ord_prod : ((μ j) * (wQ j).coeff d).coeff 0 =
            (μ j).coeff 0 * ((wQ j).coeff d).coeff 0 := by
          rw [HahnSeries.coeff_mul]
          have hmem0 : ((0 : ℤ), (0 : ℤ)) ∈
              Finset.antidiagonal (μ j).isPWO_support ((wQ j).coeff d).isPWO_support 0 ∨
              (μ j).coeff 0 * ((wQ j).coeff d).coeff 0 = 0 := by
            by_cases h1 : (μ j).coeff 0 = 0
            · exact Or.inr (by simp [h1])
            · by_cases h2 : ((wQ j).coeff d).coeff 0 = 0
              · exact Or.inr (by simp [h2])
              · exact Or.inl (Finset.mem_antidiagonal.mpr ⟨(HahnSeries.mem_support (μ j) 0).mpr h1,
                  (HahnSeries.mem_support ((wQ j).coeff d) 0).mpr h2, by simp⟩)
          have h_zero_other : ∀ p ∈
              Finset.antidiagonal (μ j).isPWO_support ((wQ j).coeff d).isPWO_support 0,
              p ≠ (0, 0) → (μ j).coeff p.1 * ((wQ j).coeff d).coeff p.2 = 0 := by
            intro ⟨a, b⟩ hab hpne
            rw [Finset.mem_antidiagonal] at hab
            by_cases ha : a < 0
            · rw [hμ_nonneg j a ha, zero_mul]
            · by_cases hb : b < 0
              · have hwb := hwQ_approx j d b hb.le
                simp only [show b ≠ 0 by omega, ↓reduceIte] at hwb
                rw [hwb, mul_zero]
              · exfalso; apply hpne; ext <;> omega
          rcases hmem0 with h0 | h0
          · rw [Finset.sum_eq_single (0, 0) (fun p hp hpne ↦ h_zero_other p hp hpne)
              (fun hnot ↦ False.elim (hnot h0))]
          · rw [h0]
            refine Finset.sum_eq_zero fun p hp ↦ ?_
            by_cases hp0 : p = (0, 0)
            · subst hp0; exact h0
            · exact h_zero_other p hp hp0
        rw [h_ord_prod]
        have hP0 := hwQ_approx j d 0 le_rfl
        simp only [↓reduceIte] at hP0
        rw [hP0]
      exact hmul0.symm
    have hμ0 := Fintype.linearIndependent_iff.mp hind_sub (fun j ↦ (μ j).coeff 0) hrel_P j₁
    exact hμ_j1_ne hμ0
  rw [hfin_eq, shiftedPartialDim_def]
  let wQ_sub : Fin r → shiftedPartialSpace K⸨X⸩ k ℓ Q := fun j ↦ ⟨wQ j, hwQ_mem j⟩
  have hind_Q_sub : LinearIndependent K⸨X⸩ wQ_sub :=
    LinearIndependent.of_comp (shiftedPartialSpace K⸨X⸩ k ℓ Q).subtype hind_Q
  simpa using hind_Q_sub.fintype_card_le_finrank

/-- **Polynomial-family (Zariski) border semicontinuity of $\Gamma_{k, \ell}$**:
if `Q ∈ (K[T])[σ]` specializes at `T = 0` to `P ∈ K[σ]`, then there exists a threshold `N`
such that every finite set `S ⊆ K` of cardinality `> N` contains a nonzero parameter `ε ∈ S`
with `shiftedPartialDim K k ℓ P ≤ shiftedPartialDim K k ℓ (map (evalRingHom ε) Q)`. -/
theorem shiftedPartialDim_le_of_evalZero_family {K : Type*} [Field K] {σ : Type*} [Finite σ]
    (k ℓ : ℕ) {Q : MvPolynomial σ (Polynomial K)} {P : MvPolynomial σ K}
    (hQ0 : MvPolynomial.map (Polynomial.evalRingHom 0) Q = P) :
    ∃ N : ℕ, ∀ S : Finset K, N < S.card →
      ∃ ε ∈ S, ε ≠ 0 ∧
        shiftedPartialDim K k ℓ P ≤
          shiftedPartialDim K k ℓ (MvPolynomial.map (Polynomial.evalRingHom ε) Q) := by
  classical
  cases nonempty_fintype σ
  let genIdx :=
    (Finset.univ : Finset σ).finsuppAntidiag k ×ˢ
      ((Finset.range (ℓ + 1)).biUnion ((Finset.univ : Finset σ).finsuppAntidiag ·))
  let vP : genIdx → MvPolynomial σ K := fun p ↦
    MvPolynomial.monomial p.1.2 1 * MvPolynomial.hasseDeriv p.1.1 P
  let vQ : genIdx → MvPolynomial σ (Polynomial K) := fun p ↦
    MvPolynomial.monomial p.1.2 1 * MvPolynomial.hasseDeriv p.1.1 Q
  have hvP_span : Submodule.span K (Set.range vP) = shiftedPartialSpace K k ℓ P := by
    rw [shiftedPartialSpace_eq_span_finset]
    congr 1; ext x; simp [vP, genIdx]
  let eIdx := Fintype.equivFin genIdx
  obtain ⟨r, a, _, hspan_sub, hind_sub⟩ :=
    Submodule.exists_linearIndependent_fin_comp K (vP ∘ eIdx.symm)
  have hfin_eq : shiftedPartialDim K k ℓ P = r := by
    have hsp : Submodule.span K (Set.range (vP ∘ eIdx.symm ∘ a)) =
        shiftedPartialSpace K k ℓ P := by
      rw [← Function.comp_assoc, hspan_sub, Set.range_comp, eIdx.symm.range_eq_univ,
        Set.image_univ, hvP_span]
    rw [shiftedPartialDim_def, ← hsp]
    simpa [Function.comp_assoc] using
      (Module.finrank_eq_card_basis (Module.Basis.span hind_sub)).trans (Fintype.card_fin r)
  let uP : Fin r → MvPolynomial σ K := vP ∘ eIdx.symm ∘ a
  let wQ : Fin r → MvPolynomial σ (Polynomial K) := vQ ∘ eIdx.symm ∘ a
  let supp : Finset (σ →₀ ℕ) := Finset.univ.biUnion fun i : Fin r ↦ (uP i).support
  let cols : supp → (Fin r → K) := fun m i ↦ (uP i).coeff m.1
  have hspan_cols : Submodule.span K (Set.range cols) = ⊤ := by
    by_contra hne
    have hdual_ne : (Submodule.span K (Set.range cols)).dualAnnihilator ≠ ⊥ := by
      rwa [ne_eq, Submodule.dualAnnihilator_eq_bot_iff]
    obtain ⟨φ, hφ_mem, hφ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdual_ne
    have hφ_zero : ∀ v ∈ Submodule.span K (Set.range cols), φ v = 0 := by
      intro v hv
      exact (Submodule.mem_dualAnnihilator φ).mp hφ_mem v hv
    let c : Fin r → K := fun i ↦ φ (Pi.single i 1)
    have hc_ne : c ≠ 0 := by
      intro hc0
      apply hφ_ne
      apply LinearMap.ext
      intro v
      have hc_at : ∀ i : Fin r, φ (Pi.single i 1) = 0 := congrFun hc0
      have hv : v = ∑ i : Fin r, v i • Pi.single i 1 := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hv, map_sum]
      simp [hc_at]
    have hsum_uP : ∑ i : Fin r, c i • uP i = 0 := by
      ext m
      rw [MvPolynomial.coeff_sum, show (0 : MvPolynomial σ K).coeff m = 0 from rfl]
      simp_rw [MvPolynomial.coeff_smul, smul_eq_mul]
      by_cases hm : m ∈ supp
      · have hm0 : φ (cols ⟨m, hm⟩) = 0 := hφ_zero _ (Submodule.subset_span ⟨⟨m, hm⟩, rfl⟩)
        have hcol_eq : cols ⟨m, hm⟩ = ∑ i : Fin r, cols ⟨m, hm⟩ i • Pi.single i 1 := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        rw [hcol_eq, map_sum] at hm0
        simpa [c, cols, mul_comm] using hm0
      · refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hni : m ∉ (uP i).support := fun hi ↦
          hm (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩)
        simp [MvPolynomial.notMem_support_iff.mp hni]
    exact hc_ne (funext (Fintype.linearIndependent_iff.mp hind_sub c hsum_uP))
  let eSupp := Fintype.equivFin supp
  obtain ⟨r', b, _, hspan_b, hind_b⟩ :=
    Submodule.exists_linearIndependent_fin_comp K (cols ∘ eSupp.symm)
  have hr'_eq : r' = r := by
    have hsp : Submodule.span K (Set.range (cols ∘ eSupp.symm ∘ b)) = ⊤ := by
      rw [← Function.comp_assoc, hspan_b, Set.range_comp, eSupp.symm.range_eq_univ,
        Set.image_univ, hspan_cols]
    have h1 := Module.finrank_eq_card_basis (Module.Basis.span hind_b)
    rw [Function.comp_assoc, hsp, finrank_top, Module.finrank_fin_fun] at h1
    simpa [Fintype.card_fin] using h1.symm
  let mIdx : Fin r → σ →₀ ℕ := fun j ↦ (eSupp.symm (b ⟨j.1, hr'_eq.symm ▸ j.2⟩)).1
  let M₀ : Matrix (Fin r) (Fin r) K := Matrix.of fun i j ↦ (uP i).coeff (mIdx j)
  have hind_M₀ : LinearIndependent K M₀.col := by
    have heq : M₀.col = fun j : Fin r ↦ (cols ∘ eSupp.symm ∘ b) ⟨j.1, hr'_eq.symm ▸ j.2⟩ := by
      ext j i; rfl
    rw [heq]
    let eqr : Fin r ≃ Fin r' := Fin.castOrderIso hr'_eq.symm |>.toEquiv
    exact hind_b.comp eqr eqr.injective
  have hM₀_det : M₀.det ≠ 0 := by
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M₀).mp
      ((Matrix.linearIndependent_col_iff_isUnit (A := M₀)).mp hind_M₀))
  let Mpoly : Matrix (Fin r) (Fin r) (Polynomial K) :=
    Matrix.of fun i j ↦ (wQ i).coeff (mIdx j)
  let Δ : Polynomial K := Mpoly.det
  have hΔ0 : Δ.eval 0 = M₀.det := by
    have hmap_wQ : ∀ i : Fin r, MvPolynomial.map (Polynomial.evalRingHom 0) (wQ i) = uP i := by
      intro i
      simp only [wQ, uP, vQ, vP, Function.comp_apply]
      rw [map_mul, MvPolynomial.map_monomial, map_one, map_hasseDeriv, hQ0]
    have hM : (Polynomial.evalRingHom 0).mapMatrix Mpoly = M₀ := by
      ext i j
      simp [Mpoly, M₀, ← hmap_wQ i, MvPolynomial.coeff_map]
    rw [← hM, ← RingHom.map_det (Polynomial.evalRingHom 0) Mpoly]
    rfl
  have hΔ_ne : Δ ≠ 0 := by
    intro h0
    rw [h0, Polynomial.eval_zero] at hΔ0
    exact hM₀_det hΔ0.symm
  refine ⟨Δ.natDegree + 1, fun S hS ↦ ?_⟩
  have hS_erase : Δ.natDegree < (S.erase 0).card := by
    have := Finset.pred_card_le_card_erase (s := S) (a := 0)
    omega
  have hnot_sub : ¬ (S.erase 0 ⊆ Δ.roots.toFinset) := by
    intro hsub
    have hle := Finset.card_le_card hsub
    have hroots := (Multiset.toFinset_card_le Δ.roots).trans (Polynomial.card_roots' Δ)
    omega
  obtain ⟨ε, hε_mem, hε_nroot⟩ := Finset.not_subset.mp hnot_sub
  have hεS : ε ∈ S := Finset.mem_of_mem_erase hε_mem
  have hε0 : ε ≠ 0 := Finset.ne_of_mem_erase hε_mem
  have hΔε : Δ.eval ε ≠ 0 := by
    intro h0
    exact hε_nroot (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hΔ_ne).mpr h0))
  refine ⟨ε, hεS, hε0, ?_⟩
  let Qε := MvPolynomial.map (Polynomial.evalRingHom ε) Q
  let uε : Fin r → MvPolynomial σ K :=
    fun i ↦ MvPolynomial.map (Polynomial.evalRingHom ε) (wQ i)
  have huε_mem : ∀ i : Fin r, uε i ∈ shiftedPartialSpace K k ℓ Qε := by
    intro i
    let p := eIdx.symm (a i)
    have hp := p.2
    simp only [genIdx, Finset.mem_product, Finset.mem_finsuppAntidiag, Finset.mem_biUnion,
      Finset.mem_range] at hp
    have hα : p.1.1.degree = k := by
      rw [Finsupp.degree_eq_sum]
      exact hp.1.1
    obtain ⟨d, hd, hβeq, _⟩ := hp.2
    have hβ : p.1.2.degree ≤ ℓ := by
      rw [Finsupp.degree_eq_sum, hβeq]
      exact Nat.lt_succ_iff.mp hd
    have huε_eq : uε i = MvPolynomial.monomial p.1.2 1 * MvPolynomial.hasseDeriv p.1.1 Qε := by
      simp only [uε, wQ, vQ, p, Qε, Function.comp_apply]
      rw [map_mul, MvPolynomial.map_monomial, map_one, map_hasseDeriv]
    rw [huε_eq]
    exact monomial_mul_hasseDeriv_mem_shiftedPartialSpace Qε hα hβ
  have hind_uε : LinearIndependent K uε := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let Mε : Matrix (Fin r) (Fin r) K := (Polynomial.evalRingHom ε).mapMatrix Mpoly
    have hMε_det : Mε.det ≠ 0 := by
      rw [← RingHom.map_det (Polynomial.evalRingHom ε) Mpoly]
      exact hΔε
    have hrow : Matrix.vecMul c Mε = 0 := by
      ext j
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, Mε, RingHom.mapMatrix_apply,
        Matrix.map_apply, Mpoly, Matrix.of_apply, Polynomial.coe_evalRingHom]
      have hj := congrArg (fun p : MvPolynomial σ K ↦ p.coeff (mIdx j)) hc
      simp only [uε, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul,
        MvPolynomial.coeff_map, Polynomial.coe_evalRingHom,
        show (0 : MvPolynomial σ K).coeff (mIdx j) = 0 from rfl] at hj
      exact hj
    have hmul_T : Mε.transpose.mulVec c = 0 := by
      simpa [Matrix.mulVec_transpose] using hrow
    have hdet_T : Mε.transpose.det ≠ 0 := by
      rw [Matrix.det_transpose]
      exact hMε_det
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet_T hmul_T)
  rw [hfin_eq, shiftedPartialDim_def]
  let uε_sub : Fin r → shiftedPartialSpace K k ℓ Qε := fun i ↦ ⟨uε i, huε_mem i⟩
  have hind_sub_ε : LinearIndependent K uε_sub :=
    LinearIndependent.of_comp (shiftedPartialSpace K k ℓ Qε).subtype hind_uε
  simpa using hind_sub_ε.fintype_card_le_finrank

/-- Over an infinite field `K`, if `Q ∈ (K[T])[σ]` specializes at `T = 0` to `P ∈ K[σ]`, then
there exists `ε ≠ 0` in `K` with
`shiftedPartialDim K k ℓ P ≤ shiftedPartialDim K k ℓ (Q|_{T = ε})`. -/
theorem shiftedPartialDim_le_sSup_of_evalZero_family {K : Type*} [Field K] [Infinite K]
    {σ : Type*} [Finite σ] (k ℓ : ℕ) {Q : MvPolynomial σ (Polynomial K)}
    {P : MvPolynomial σ K} (hQ0 : MvPolynomial.map (Polynomial.evalRingHom 0) Q = P) :
    ∃ ε : K, ε ≠ 0 ∧
      shiftedPartialDim K k ℓ P ≤
        shiftedPartialDim K k ℓ (MvPolynomial.map (Polynomial.evalRingHom ε) Q) := by
  obtain ⟨N, hN⟩ := shiftedPartialDim_le_of_evalZero_family k ℓ hQ0
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq K (N + 1)
  obtain ⟨ε, _, hε0, hle⟩ := hN S (by omega)
  exact ⟨ε, hε0, hle⟩

end BorderSemicontinuity

/-! ### 5. Characteristic-Two and Non-Degenerate Witnesses -/

section Witnesses

/-- In characteristic `2`, the `(2, 0)`-shifted partial derivative space of `X 0 ^ 2` over `ZMod 2`
has dimension `1` (whereas ordinary iterated partial derivatives annihilate `X 0 ^ 2`). -/
private example :
    shiftedPartialDim (ZMod 2) 2 0 (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) (ZMod 2)) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdeg : (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) (ZMod 2)).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_pow _ 2).trans (by simp)
  have hle : shiftedPartialDim (ZMod 2) 2 0
      (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) (ZMod 2)) ≤ 1 := by
    have h1 := shiftedPartialDim_le_card_monomials (F := ZMod 2) 2 0
      (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) (ZMod 2))
    have hsub : (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) (ZMod 2)).totalDegree - 2 = 0 := by
      omega
    rw [hsub, Fintype.card_fin, add_zero] at h1
    simpa using h1
  have h1 : (1 : MvPolynomial (Fin 1) (ZMod 2)) ∈
      shiftedPartialSpace (ZMod 2) 2 0 (MvPolynomial.X 0 ^ 2) := by
    have hα : (Finsupp.single (0 : Fin 1) 2).degree = 2 := by simp
    have hd : MvPolynomial.hasseDeriv (Finsupp.single (0 : Fin 1) 2)
        (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) (ZMod 2)) = 1 := by
      rw [show (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) (ZMod 2)) ^ 2 =
          MvPolynomial.monomial (Finsupp.single 0 2) 1 by
        simp [MvPolynomial.X_pow_eq_monomial]]
      rw [MvPolynomial.hasseDeriv_monomial]
      simp
    rw [← hd]
    exact hasseDeriv_mem_shiftedPartialSpace_zero _ hα
  have hge : 1 ≤ shiftedPartialDim (ZMod 2) 2 0
      (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) (ZMod 2)) := by
    rw [shiftedPartialDim_def]
    refine Module.finrank_pos_iff.mpr ?_
    exact ⟨⟨1, h1⟩, 0, fun h ↦
      (one_ne_zero : (1 : MvPolynomial (Fin 1) (ZMod 2)) ≠ 0) (congrArg Subtype.val h)⟩
  omega

/-- Over `ℚ` in `2` variables, `X 0 * X 1` has `shiftedPartialDim ℚ 1 0 (X 0 * X 1) = 2`. -/
private example :
    shiftedPartialDim ℚ 1 0
      (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) = 2 := by
  let f : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 * MvPolynomial.X 1
  have hsub : shiftedPartialSpace ℚ 1 0 f =
      Submodule.span ℚ ({MvPolynomial.X 0, MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) ℚ)) := by
    refine le_antisymm ?_ ?_
    · rw [shiftedPartialSpace_def, Submodule.span_le]
      rintro _ ⟨α, β, hα, hβ, rfl⟩
      have hβ0 : β = 0 := by
        ext i
        have hsum : ∑ j : Fin 2, β j = 0 := by
          rw [← Finsupp.degree_eq_sum]
          exact Nat.le_zero.mp hβ
        exact Nat.eq_zero_of_le_zero
          ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hsum.le)
      rw [hβ0, MvPolynomial.monomial_zero', MvPolynomial.C_1, one_mul]
      have hsum : α 0 + α 1 = 1 := by
        simpa [Finsupp.degree_eq_sum, Finsupp.sum_fintype] using hα
      have hcases : α = Finsupp.single 0 1 ∨ α = Finsupp.single 1 1 := by
        rcases (by omega : (α 0 = 1 ∧ α 1 = 0) ∨ (α 0 = 0 ∧ α 1 = 1)) with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · left; ext i; fin_cases i <;> simp [h0, h1]
        · right; ext i; fin_cases i <;> simp [h0, h1]
      rcases hcases with rfl | rfl
      · have hd : MvPolynomial.hasseDeriv (Finsupp.single (0 : Fin 2) 1) f = MvPolynomial.X 1 := by
          simp [f, MvPolynomial.hasseDeriv_single_one]
        rw [hd]
        exact Submodule.subset_span (by simp)
      · have hd : MvPolynomial.hasseDeriv (Finsupp.single (1 : Fin 2) 1) f = MvPolynomial.X 0 := by
          simp [f, MvPolynomial.hasseDeriv_single_one]
        rw [hd]
        exact Submodule.subset_span (by simp)
    · rw [Submodule.span_le]
      rintro x (rfl | rfl)
      · have hd : MvPolynomial.hasseDeriv (Finsupp.single (1 : Fin 2) 1) f = MvPolynomial.X 0 := by
          simp [f, MvPolynomial.hasseDeriv_single_one]
        rw [← hd]
        exact hasseDeriv_mem_shiftedPartialSpace_zero f (by simp)
      · have hd : MvPolynomial.hasseDeriv (Finsupp.single (0 : Fin 2) 1) f = MvPolynomial.X 1 := by
          simp [f, MvPolynomial.hasseDeriv_single_one]
        rw [← hd]
        exact hasseDeriv_mem_shiftedPartialSpace_zero f (by simp)
  rw [shiftedPartialDim_def, hsub]
  let b : Fin 2 → MvPolynomial (Fin 2) ℚ := ![MvPolynomial.X 0, MvPolynomial.X 1]
  have hrange : Set.range b = {MvPolynomial.X 0, MvPolynomial.X 1} := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff, b,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun h ↦ h.elim (fun h0 ↦ Or.inl h0.symm) (fun h1 ↦ Or.inr h1.symm),
      fun h ↦ h.elim (fun h0 ↦ Or.inl h0.symm) (fun h1 ↦ Or.inr h1.symm)⟩
  have hind : LinearIndependent ℚ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrArg (fun p : MvPolynomial (Fin 2) ℚ ↦ p.coeff (Finsupp.single 0 1)) hc
    have h1 := congrArg (fun p : MvPolynomial (Fin 2) ℚ ↦ p.coeff (Finsupp.single 1 1)) hc
    simp only [Fin.sum_univ_two, b, Matrix.cons_val_zero, Matrix.cons_val_one,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_smul, smul_eq_mul,
      MvPolynomial.coeff_X,
      show (0 : MvPolynomial (Fin 2) ℚ).coeff (Finsupp.single 0 1) = 0 from rfl,
      show (0 : MvPolynomial (Fin 2) ℚ).coeff (Finsupp.single 1 1) = 0 from rfl] at h0 h1
    have hne01 : (Finsupp.single (1 : Fin 2) 1) ≠ Finsupp.single 0 1 := by
      intro h; have := Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0) |>.mp h; cases this
    fin_cases i
    · simpa [hne01] using h0
    · simpa [hne01.symm] using h1
  rw [← hrange]
  exact (Module.finrank_eq_card_basis (Module.Basis.span hind)).trans (Fintype.card_fin 2)

end Witnesses

end PaperLib.Computability.Circuit

