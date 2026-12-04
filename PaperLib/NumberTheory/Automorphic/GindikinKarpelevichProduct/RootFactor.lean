/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.GindikinKarpelevichProduct.WeylInversionCocycle

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unramified Gindikin–Karpelevich Root Factors and Intertwining Normalization

This module develops the algebraic calculus of finite-subset unramified Gindikin–Karpelevich
products `gindikinKarpelevichFactor`, their pole-free and contragredient-symmetric Plancherel
identities under explicit non-degeneracy assumptions, and their specialization
`weylGindikinKarpelevichFactor` to Weyl inversion finsets of a `RootPairing` via
`AutomorphicForm.GindikinKarpelevich.WeylCocycle`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.AutomorphicForm.gindikinKarpelevichFactor`: finite product
  `∏ α ∈ I, (1 - q⁻¹ * χ α) / (1 - χ α)`.
- `PaperLib.AutomorphicForm.weylGindikinKarpelevichFactor`: specialization of
  `gindikinKarpelevichFactor` to `WeylCocycle.weylInversionFinset P b w` and `evalCoroot χ`.

## Main results

- `PaperLib.AutomorphicForm.gindikinKarpelevichFactor_def`,
  `PaperLib.AutomorphicForm.gindikinKarpelevichFactor_empty`,
  `PaperLib.AutomorphicForm.gindikinKarpelevichFactor_singleton`,
  `PaperLib.AutomorphicForm.gindikinKarpelevichFactor_insert`,
  `PaperLib.AutomorphicForm.gindikinKarpelevichFactor_disjUnion_map`: combinatorial laws for finite
  root-subset Gindikin–Karpelevich products.
- `PaperLib.AutomorphicForm.gindikinKarpelevichFactor_mul_prod_one_sub`,
  `PaperLib.AutomorphicForm.gindikinKarpelevichFactor_eq_div_prod`,
  `PaperLib.AutomorphicForm.gindikinKarpelevichFactor_ne_zero`,
  `PaperLib.AutomorphicForm.gindikinKarpelevichFactor_mul_inv`: pole-free denominator clearing,
  product-of-quotients ratio form, nonvanishing criterion, and symmetric contragredient product.
- `PaperLib.AutomorphicForm.weylGindikinKarpelevichFactor_def`,
  `PaperLib.AutomorphicForm.weylGindikinKarpelevichFactor_eq_gkWeylProduct`,
  `PaperLib.AutomorphicForm.weylGindikinKarpelevichFactor_one`,
  `PaperLib.AutomorphicForm.weylGindikinKarpelevichFactor_ofIdx`,
  `PaperLib.AutomorphicForm.weylGindikinKarpelevichFactor_longestElement`: specialization to
  `WeylCocycle.gkWeylProduct`, identity, simple reflections, and the longest Weyl element.
- `PaperLib.AutomorphicForm.weylGindikinKarpelevichFactor_mul`,
  `PaperLib.AutomorphicForm.intertwining_spherical_weylGindikinKarpelevich`,
  `PaperLib.AutomorphicForm.normalizedIntertwining_spherical_fixed_of_regular`: non-cancelling
  Weyl cocycle, spherical intertwining eigenvalue formula, and regular Casselman–Langlands
  fixed-vector normalization.

## References

- F. Bruhat and J. Tits, *Groupes réductifs sur un corps local : I. Données radicielles valuées*,
  Publ. Math. IHÉS **41** (1972), 5–251, DOI `10.1007/bf02715544`.
- R. P. Langlands, *On the Functional Equations Satisfied by Eisenstein Series*, Lecture Notes in
  Math. **544**, Springer, 1976, DOI `10.1007/bfb0079929`.
- W. Casselman, *The unramified principal series of `p`-adic groups. I. The spherical function*,
  Compositio Math. **40** (1980), 387–406, §3.
- C. Mœglin and J.-L. Waldspurger, *Spectral Decomposition and Eisenstein Series*, Cambridge
  Tracts in Math. **113**, Cambridge University Press, 1995, DOI `10.1017/cbo9780511470905`.
-/

public section

open AutomorphicForm.GindikinKarpelevich

namespace PaperLib.AutomorphicForm

/-! ### Core finite-subset unramified Gindikin–Karpelevich factor -/

section FinsetFactor

/-- Unramified Gindikin–Karpelevich product `∏ α ∈ I, (1 - q⁻¹ * χ α) / (1 - χ α)` over a
finite subset `I : Finset Φ`. At poles `χ α = 1`, Lean division on `ℂ` totalizes to `0`;
non-degeneracy hypotheses (`q ≠ 0`, `χ α ≠ 0`, `χ α ≠ 1`, `χ α ≠ q`) are tracked explicitly
in the lemmas below. -/
@[expose] noncomputable def gindikinKarpelevichFactor {Φ : Type*} (I : Finset Φ) (q : ℂ)
    (χ : Φ → ℂ) : ℂ :=
  ∏ α ∈ I, (1 - q⁻¹ * χ α) / (1 - χ α)

/-- Definitional product expansion of `gindikinKarpelevichFactor`. -/
theorem gindikinKarpelevichFactor_def {Φ : Type*} (I : Finset Φ) (q : ℂ) (χ : Φ → ℂ) :
    gindikinKarpelevichFactor I q χ = ∏ α ∈ I, (1 - q⁻¹ * χ α) / (1 - χ α) :=
  rfl

/-- The empty-set Gindikin–Karpelevich factor equals `1`. -/
@[simp, grind =]
theorem gindikinKarpelevichFactor_empty {Φ : Type*} (q : ℂ) (χ : Φ → ℂ) :
    gindikinKarpelevichFactor (∅ : Finset Φ) q χ = 1 :=
  Finset.prod_empty

/-- A singleton Gindikin–Karpelevich factor equals `(1 - q⁻¹ * χ α) / (1 - χ α)`. -/
@[simp, grind =]
theorem gindikinKarpelevichFactor_singleton {Φ : Type*} (α : Φ) (q : ℂ) (χ : Φ → ℂ) :
    gindikinKarpelevichFactor ({α} : Finset Φ) q χ = (1 - q⁻¹ * χ α) / (1 - χ α) :=
  Finset.prod_singleton _ α

/-- Inserting an element `α ∉ I` multiplies `gindikinKarpelevichFactor` by the rank-one
factor at `α`. -/
theorem gindikinKarpelevichFactor_insert {Φ : Type*} [DecidableEq Φ] {α : Φ} {I : Finset Φ}
    (hα : α ∉ I) (q : ℂ) (χ : Φ → ℂ) :
    gindikinKarpelevichFactor (insert α I) q χ =
      ((1 - q⁻¹ * χ α) / (1 - χ α)) * gindikinKarpelevichFactor I q χ :=
  Finset.prod_insert hα

/-- Multiplicativity of `gindikinKarpelevichFactor` across a disjoint union `I₁₂ = I₂ ⊔ τ(I₁)`
for an embedding `τ : Φ₁ ↪ Φ₂` compatible with `χ` and `χ₂`. -/
theorem gindikinKarpelevichFactor_disjUnion_map {Φ₁ Φ₂ : Type*}
    {I₁ : Finset Φ₁} {I₂ I₁₂ : Finset Φ₂} {τ : Φ₁ ↪ Φ₂}
    (hdisj : Disjoint I₂ (I₁.map τ)) (hunion : I₁₂ = Finset.disjUnion I₂ (I₁.map τ) hdisj)
    {q : ℂ} {χ : Φ₂ → ℂ} {χ₂ : Φ₁ → ℂ} (hshift : ∀ β ∈ I₁, χ (τ β) = χ₂ β) :
    gindikinKarpelevichFactor I₁₂ q χ =
      gindikinKarpelevichFactor I₁ q χ₂ * gindikinKarpelevichFactor I₂ q χ := by
  rw [gindikinKarpelevichFactor_def, gindikinKarpelevichFactor_def,
    gindikinKarpelevichFactor_def, hunion, Finset.prod_disjUnion, Finset.prod_map, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun β hβ ↦ ?_
  simp only [hshift β hβ]

private lemma prod_one_sub_ne_zero {Φ : Type*} {I : Finset Φ} {χ : Φ → ℂ}
    (hden : ∀ α ∈ I, χ α ≠ 1) : (∏ α ∈ I, (1 - χ α)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun α hα ↦ sub_ne_zero.mpr (hden α hα).symm

/-- Pole-free denominator clearing for `gindikinKarpelevichFactor` when `χ α ≠ 1` on `I`. -/
theorem gindikinKarpelevichFactor_mul_prod_one_sub {Φ : Type*} {I : Finset Φ}
    {q : ℂ} {χ : Φ → ℂ} (hden : ∀ α ∈ I, χ α ≠ 1) :
    gindikinKarpelevichFactor I q χ * (∏ α ∈ I, (1 - χ α)) = ∏ α ∈ I, (1 - q⁻¹ * χ α) := by
  rw [gindikinKarpelevichFactor_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun α hα ↦ ?_
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr (hden α hα).symm)

/-- Ratio-of-products representation of `gindikinKarpelevichFactor` away from the poles
`χ α = 1`. -/
theorem gindikinKarpelevichFactor_eq_div_prod {Φ : Type*} {I : Finset Φ}
    {q : ℂ} {χ : Φ → ℂ} (hden : ∀ α ∈ I, χ α ≠ 1) :
    gindikinKarpelevichFactor I q χ =
      (∏ α ∈ I, (1 - q⁻¹ * χ α)) / ∏ α ∈ I, (1 - χ α) :=
  eq_div_of_mul_eq (prod_one_sub_ne_zero hden) (gindikinKarpelevichFactor_mul_prod_one_sub hden)

/-- Explicit nonvanishing criterion for `gindikinKarpelevichFactor`: if `q ≠ 0` and every root
`α ∈ I` avoids both the zero locus `χ α = q` and the pole locus `χ α = 1`, then
`gindikinKarpelevichFactor I q χ ≠ 0`. -/
theorem gindikinKarpelevichFactor_ne_zero {Φ : Type*} {I : Finset Φ}
    {q : ℂ} {χ : Φ → ℂ} (hq : q ≠ 0) (hnum : ∀ α ∈ I, χ α ≠ q)
    (hden : ∀ α ∈ I, χ α ≠ 1) : gindikinKarpelevichFactor I q χ ≠ 0 := by
  rw [gindikinKarpelevichFactor_def, Finset.prod_ne_zero_iff]
  intro α hα
  have hq_mul : q * (1 - q⁻¹ * χ α) = q - χ α := by
    rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hq, one_mul]
  have hnumer : 1 - q⁻¹ * χ α ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hq_mul
    exact hnum α hα (sub_eq_zero.mp hq_mul.symm).symm
  exact div_ne_zero hnumer (sub_ne_zero.mpr (hden α hα).symm)

/-- Symmetric contragredient product identity for
`gindikinKarpelevichFactor I q χ * gindikinKarpelevichFactor I q (fun α ↦ (χ α)⁻¹)` under
`q ≠ 0`, `χ α ≠ 0`, and `χ α ≠ 1`, together with nonvanishing of the symmetric denominator
`∏ α ∈ I, (1 - χ α) * (1 - (χ α)⁻¹)`. -/
theorem gindikinKarpelevichFactor_mul_inv {Φ : Type*} {I : Finset Φ}
    {q : ℂ} {χ : Φ → ℂ} (hq : q ≠ 0) (hχ₀ : ∀ α ∈ I, χ α ≠ 0)
    (hden : ∀ α ∈ I, χ α ≠ 1) :
    gindikinKarpelevichFactor I q χ * gindikinKarpelevichFactor I q (fun α ↦ (χ α)⁻¹) =
        (∏ α ∈ I, (1 - q⁻¹ * χ α) * (1 - q⁻¹ * (χ α)⁻¹)) /
          ∏ α ∈ I, (1 - χ α) * (1 - (χ α)⁻¹) ∧
      gindikinKarpelevichFactor I q χ * gindikinKarpelevichFactor I q (fun α ↦ (χ α)⁻¹) =
        (∏ α ∈ I, (q ^ 2 - q * (χ α + (χ α)⁻¹) + 1)) /
          (q ^ (2 * I.card) * ∏ α ∈ I, (2 - (χ α + (χ α)⁻¹))) ∧
      (∏ α ∈ I, (1 - χ α) * (1 - (χ α)⁻¹)) ≠ 0 := by
  have hden_inv : ∀ α ∈ I, (χ α)⁻¹ ≠ 1 := by
    intro α hα h
    have hmul : (χ α)⁻¹ * χ α = 1 := inv_mul_cancel₀ (hχ₀ α hα)
    rw [h, one_mul] at hmul
    exact hden α hα hmul
  have hsymm_eq :
      gindikinKarpelevichFactor I q χ * gindikinKarpelevichFactor I q (fun α ↦ (χ α)⁻¹) =
        (∏ α ∈ I, (1 - q⁻¹ * χ α) * (1 - q⁻¹ * (χ α)⁻¹)) /
          ∏ α ∈ I, (1 - χ α) * (1 - (χ α)⁻¹) := by
    rw [gindikinKarpelevichFactor_eq_div_prod hden,
      gindikinKarpelevichFactor_eq_div_prod hden_inv, div_mul_div_comm,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have hden_ne : (∏ α ∈ I, (1 - χ α) * (1 - (χ α)⁻¹)) ≠ 0 := by
    rw [Finset.prod_mul_distrib]
    exact mul_ne_zero (prod_one_sub_ne_zero hden) (prod_one_sub_ne_zero hden_inv)
  refine ⟨hsymm_eq, ?_, hden_ne⟩
  rw [hsymm_eq]
  have hnum_clear :
      q ^ (2 * I.card) * ∏ α ∈ I, (1 - q⁻¹ * χ α) * (1 - q⁻¹ * (χ α)⁻¹) =
        ∏ α ∈ I, (q ^ 2 - q * (χ α + (χ α)⁻¹) + 1) := by
    rw [pow_mul, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun α hα ↦ ?_
    have hz : χ α ≠ 0 := hχ₀ α hα
    field_simp [hq, hz]
    ring
  have hden_clear :
      ∏ α ∈ I, (1 - χ α) * (1 - (χ α)⁻¹) = ∏ α ∈ I, (2 - (χ α + (χ α)⁻¹)) := by
    refine Finset.prod_congr rfl fun α hα ↦ ?_
    have hz : χ α ≠ 0 := hχ₀ α hα
    field_simp [hz]
    ring
  have hqpow : q ^ (2 * I.card) ≠ 0 := pow_ne_zero _ hq
  rw [← hden_clear, ← mul_div_mul_left _ _ hqpow, hnum_clear]

end FinsetFactor

/-! ### Root-pairing specialization and Weyl-group intertwining normalization -/

section WeylRootFactor

variable {ι R M N : Type*} [CommRing R] [CharZero R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) (b : P.Base) [Fintype ι] [DecidablePred b.IsPos]

/-- Weyl-group specialization of `gindikinKarpelevichFactor` to the Weyl inversion finset
`WeylCocycle.weylInversionFinset P b w` and coroot parameter values `evalCoroot χ`. -/
@[expose] noncomputable def weylGindikinKarpelevichFactor {X : Type*} (q : ℂ)
    (evalCoroot : X → ι → ℂ) (w : P.weylGroup) (χ : X) : ℂ :=
  gindikinKarpelevichFactor (WeylCocycle.weylInversionFinset P b w) q (evalCoroot χ)

/-- Definitional expansion of `weylGindikinKarpelevichFactor` in terms of
`gindikinKarpelevichFactor`. -/
theorem weylGindikinKarpelevichFactor_def {X : Type*} (q : ℂ) (evalCoroot : X → ι → ℂ)
    (w : P.weylGroup) (χ : X) :
    weylGindikinKarpelevichFactor P b q evalCoroot w χ =
      gindikinKarpelevichFactor (WeylCocycle.weylInversionFinset P b w) q (evalCoroot χ) :=
  rfl

/-- Agreement of `weylGindikinKarpelevichFactor` with `WeylCocycle.gkWeylProduct` specialized to
the constant inverse residue parameter `fun _ ↦ q⁻¹`. -/
theorem weylGindikinKarpelevichFactor_eq_gkWeylProduct {X : Type*} (q : ℂ)
    (evalCoroot : X → ι → ℂ) (w : P.weylGroup) (χ : X) :
    weylGindikinKarpelevichFactor P b q evalCoroot w χ =
      WeylCocycle.gkWeylProduct P b (WeylCocycle.unramifiedEulerQuotient (fun _ ↦ q⁻¹))
        evalCoroot w χ :=
  rfl

/-- At the identity element `1 : P.weylGroup`, `weylGindikinKarpelevichFactor` equals `1`. -/
@[simp]
theorem weylGindikinKarpelevichFactor_one {X : Type*} (q : ℂ) (evalCoroot : X → ι → ℂ)
    (χ : X) : weylGindikinKarpelevichFactor P b q evalCoroot 1 χ = 1 := by
  rw [weylGindikinKarpelevichFactor_eq_gkWeylProduct, WeylCocycle.gkWeylProduct_one]

/-- On a simple reflection `s_i` (`i ∈ b.support`) of a crystallographic reduced root pairing,
`weylGindikinKarpelevichFactor` reduces to the single rank-one factor at `i`. -/
@[simp]
theorem weylGindikinKarpelevichFactor_ofIdx [IsDomain R] [P.IsCrystallographic] [P.IsReduced]
    {X : Type*} (q : ℂ) (evalCoroot : X → ι → ℂ) {i : ι} (hi : i ∈ b.support) (χ : X) :
    weylGindikinKarpelevichFactor P b q evalCoroot (RootPairing.weylGroup.ofIdx P i) χ =
      (1 - q⁻¹ * evalCoroot χ i) / (1 - evalCoroot χ i) := by
  rw [weylGindikinKarpelevichFactor_def, WeylCocycle.weylInversionFinset_ofIdx P b hi,
    gindikinKarpelevichFactor_singleton]

/-- At `TauCeti.longestElement P b`, `weylGindikinKarpelevichFactor` equals
`gindikinKarpelevichFactor` over the full positive-root finset `WeylCocycle.posRootFinset P b`. -/
theorem weylGindikinKarpelevichFactor_longestElement [IsDomain R] [P.IsCrystallographic]
    [P.IsReduced] {X : Type*} (q : ℂ) (evalCoroot : X → ι → ℂ) (χ : X) :
    weylGindikinKarpelevichFactor P b q evalCoroot (TauCeti.longestElement P b) χ =
      gindikinKarpelevichFactor (WeylCocycle.posRootFinset P b) q (evalCoroot χ) := by
  rw [weylGindikinKarpelevichFactor_def, WeylCocycle.weylInversionFinset_longestElement]

/-- Multiplicative `1`-cocycle law for `weylGindikinKarpelevichFactor` across non-cancelling pairs
`(w₁, w₂)` in `P.weylGroup` when `evalCoroot` is `W`-equivariant. -/
theorem weylGindikinKarpelevichFactor_mul {X : Type*} [MulAction P.weylGroup X] (q : ℂ)
    (evalCoroot : X → ι → ℂ)
    (heval : ∀ (g : P.weylGroup) (θ : X) (α : ι),
      evalCoroot (g • θ) α = evalCoroot θ (P.weylGroupToPerm g⁻¹ α))
    {w₁ w₂ : P.weylGroup} (χ : X)
    (hnocancel : ∀ α ∈ WeylCocycle.weylInversionFinset P b w₂,
      ¬ b.IsPos (P.weylGroupToPerm (w₁ * w₂) α)) :
    weylGindikinKarpelevichFactor P b q evalCoroot (w₁ * w₂) χ =
      weylGindikinKarpelevichFactor P b q evalCoroot w₁ (w₂ • χ) *
        weylGindikinKarpelevichFactor P b q evalCoroot w₂ χ := by
  simp only [weylGindikinKarpelevichFactor_eq_gkWeylProduct]
  exact WeylCocycle.gkWeylProduct_mul P b _ evalCoroot heval (fun _ _ _ ↦ rfl) χ hnocancel

/-- **Spherical Eigenvalue Theorem for `weylGindikinKarpelevichFactor`**: on a finite
crystallographic reduced root pairing, any intertwining operator family satisfying the identity law,
non-cancelling cocycle, and rank-one simple-reflection eigenvalue formula acts on `f₀ χ` by
`weylGindikinKarpelevichFactor P b q evalCoroot w χ`. -/
theorem intertwining_spherical_weylGindikinKarpelevich [IsDomain R] [P.IsCrystallographic]
    [P.IsReduced] {X V : Type*} [MulAction P.weylGroup X] [AddCommGroup V] [Module ℂ V]
    (q : ℂ) (evalCoroot : X → ι → ℂ) (M : P.weylGroup → X → (V →ₗ[ℂ] V)) (f₀ : X → V)
    (heval : ∀ (g : P.weylGroup) (θ : X) (α : ι),
      evalCoroot (g • θ) α = evalCoroot θ (P.weylGroupToPerm g⁻¹ α))
    (hM_one : ∀ θ : X, M 1 θ (f₀ θ) = f₀ θ)
    (hM_mul : ∀ (w₁ w₂ : P.weylGroup) (θ : X),
      (∀ α ∈ WeylCocycle.weylInversionFinset P b w₂,
        ¬ b.IsPos (P.weylGroupToPerm (w₁ * w₂) α)) →
        M (w₁ * w₂) θ = (M w₁ (w₂ • θ)).comp (M w₂ θ))
    (hM_simple : ∀ i ∈ b.support, ∀ θ : X,
      M (RootPairing.weylGroup.ofIdx P i) θ (f₀ θ) =
        ((1 - q⁻¹ * evalCoroot θ i) / (1 - evalCoroot θ i)) •
          f₀ (RootPairing.weylGroup.ofIdx P i • θ))
    (w : P.weylGroup) (χ : X) :
    M w χ (f₀ χ) = weylGindikinKarpelevichFactor P b q evalCoroot w χ • f₀ (w • χ) := by
  rw [weylGindikinKarpelevichFactor_eq_gkWeylProduct]
  exact WeylCocycle.intertwining_spherical_eigenvalue P b
    (WeylCocycle.unramifiedEulerQuotient (fun _ ↦ q⁻¹)) evalCoroot M f₀ heval (fun _ _ _ ↦ rfl)
    hM_one hM_mul hM_simple w χ

/-- **Casselman–Langlands Regular Normalization Theorem**: under explicit non-degeneracy
(`q ≠ 0`, `evalCoroot χ α ≠ q`, `evalCoroot χ α ≠ 1` across `Φ⁺(w)`), the normalized intertwining
operator maps `f₀ χ` directly to `f₀ (w • χ)`. -/
theorem normalizedIntertwining_spherical_fixed_of_regular {X V : Type*}
    [MulAction P.weylGroup X] [AddCommGroup V] [Module ℂ V]
    (q : ℂ) (evalCoroot : X → ι → ℂ) (M : P.weylGroup → X → (V →ₗ[ℂ] V)) (f₀ : X → V)
    {w : P.weylGroup} {χ : X}
    (hMsph : M w χ (f₀ χ) = weylGindikinKarpelevichFactor P b q evalCoroot w χ • f₀ (w • χ))
    (hq : q ≠ 0)
    (hnum : ∀ α ∈ WeylCocycle.weylInversionFinset P b w, evalCoroot χ α ≠ q)
    (hden : ∀ α ∈ WeylCocycle.weylInversionFinset P b w, evalCoroot χ α ≠ 1) :
    WeylCocycle.normalizedIntertwining M
        (weylGindikinKarpelevichFactor P b q evalCoroot) w χ (f₀ χ) =
      f₀ (w • χ) := by
  have hne : weylGindikinKarpelevichFactor P b q evalCoroot w χ ≠ 0 :=
    gindikinKarpelevichFactor_ne_zero hq hnum hden
  exact WeylCocycle.normalizedIntertwining_spherical_fixed P b
    (WeylCocycle.unramifiedEulerQuotient (fun _ ↦ q⁻¹)) evalCoroot M f₀ hMsph hne

end WeylRootFactor

/-! ### Non-vacuity and boundary-sharpness examples -/

section Examples

attribute [local instance] Classical.propDecidable

private lemma sl3_half_zpow_ne_three {m : ℤ} : (1 / 2 : ℂ) ^ m ≠ (3 : ℂ) := by
  intro hm
  rcases le_or_gt 0 m with hm_nonneg | hm_neg
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm_nonneg
    have hk : ((2 : ℂ) ^ k) ≠ 0 := pow_ne_zero k two_ne_zero
    simp only [zpow_natCast, one_div, inv_pow] at hm
    have hpow : (2 : ℂ) ^ k * 3 = 1 := by
      rw [← hm, mul_inv_cancel₀ hk]
    have heq : ((2 ^ k * 3 : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by
      push_cast
      exact hpow
    have hnat := Nat.cast_injective heq
    omega
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, m = -((k + 1 : ℕ) : ℤ) := ⟨(-m - 1).toNat, by omega⟩
    simp only [hk, zpow_neg, zpow_natCast, one_div, inv_pow, inv_inv] at hm
    have heq : ((2 ^ (k + 1) : ℕ) : ℂ) = ((3 : ℕ) : ℂ) := by
      push_cast
      exact hm
    have hnat := Nat.cast_injective heq
    rcases k with _ | k'
    · revert hnat; decide
    · have h4 : 2 ^ 2 ≤ 2 ^ (k' + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega

private lemma sl3_half_zpow_ne_one {m : ℤ} (hm : m ≠ 0) : (1 / 2 : ℂ) ^ m ≠ (1 : ℂ) := by
  intro h1
  rcases lt_or_gt_of_ne hm with hneg | hpos
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, m = -((k + 1 : ℕ) : ℤ) := ⟨(-m - 1).toNat, by omega⟩
    simp only [hk, zpow_neg, zpow_natCast, one_div, inv_pow, inv_inv] at h1
    have heq : ((2 ^ (k + 1) : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by
      push_cast
      exact h1
    have hnat := Nat.cast_injective heq
    have h2 : 2 ≤ 2 ^ (k + 1) := Nat.le_self_pow (Nat.succ_ne_zero k) 2
    omega
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, m = ((k + 1 : ℕ) : ℤ) := ⟨(m - 1).toNat, by omega⟩
    simp only [hk, zpow_natCast, one_div, inv_pow] at h1
    have hinv : (2 : ℂ) ^ (k + 1) = 1 := inv_eq_one.mp h1
    have heq : ((2 ^ (k + 1) : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by
      push_cast
      exact hinv
    have hnat := Nat.cast_injective heq
    have h2 : 2 ≤ 2 ^ (k + 1) := Nat.le_self_pow (Nat.succ_ne_zero k) 2
    omega

private lemma sl3_coroot_regular_ones (β : Fin 6) :
    WeylCocycle.sl3RootPairing.coroot' β (![1, 1] : Fin 2 → ℤ) ≠ 0 := by
  let p := (TauCeti.DynkinType.typeAIndexEquiv 2).symm β
  have hpβ : TauCeti.DynkinType.typeAIndexEquiv 2 p = β := Equiv.apply_symm_apply _ β
  change WeylCocycle.sl3RootPairing.toLinearMap (![1, 1] : Fin 2 → ℤ)
    (WeylCocycle.sl3RootPairing.coroot β) ≠ 0
  rw [TauCeti.DynkinType.toLinearMap_typeASimplyConnectedRootDatum, ← hpβ]
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul, TauCeti.DynkinType.coroot_typeAIndexEquiv]
  have hsum : ∀ a : Fin 3,
      (if a ≤ (0 : Fin 2).castSucc then (1 : ℤ) else 0) +
        (if a ≤ (1 : Fin 2).castSucc then (1 : ℤ) else 0) = 2 - (a : ℤ) := by
    rintro ⟨av, hav⟩
    simp only [Fin.le_def, Fin.val_castSucc, Fin.val_zero, Fin.val_one]
    omega
  let a := p.val.fst
  let b := p.val.snd
  have heq :
      ((if a ≤ (0 : Fin 2).castSucc then (1 : ℤ) else 0) -
          (if b ≤ (0 : Fin 2).castSucc then (1 : ℤ) else 0)) +
        ((if a ≤ (1 : Fin 2).castSucc then (1 : ℤ) else 0) -
          (if b ≤ (1 : Fin 2).castSucc then (1 : ℤ) else 0)) =
        (b : ℤ) - (a : ℤ) := by
    linarith [hsum a, hsum b]
  rw [heq]
  have hne : (a : ℕ) ≠ (b : ℕ) := fun h ↦ p.property (Fin.ext h)
  omega

-- Non-vacuity witness on `SL₃` (`A₂`): longest-element evaluation `275 / 81` and
-- Casselman–Langlands fixed spherical vector for the two-`K`-type intertwining operator.
example :
    let q₃ : Fin 6 → ℂ := fun _ ↦ (3 : ℂ)⁻¹
    let ev₃ := WeylCocycle.weightZPowCorootEval WeylCocycle.sl3RootPairing (1 / 2 : ℂ)
    let χ₃ : Fin 2 → ℤ := ![1, 1]
    let M₃ := WeylCocycle.twoKTypeIntertwining WeylCocycle.sl3RootPairing WeylCocycle.sl3Base
      q₃ ev₃
    weylGindikinKarpelevichFactor WeylCocycle.sl3RootPairing WeylCocycle.sl3Base
        (3 : ℂ) ev₃ WeylCocycle.sl3Longest χ₃ = (275 / 81 : ℂ) ∧
      WeylCocycle.normalizedIntertwining M₃
          (weylGindikinKarpelevichFactor WeylCocycle.sl3RootPairing WeylCocycle.sl3Base
            (3 : ℂ) ev₃)
          WeylCocycle.sl3Longest χ₃ WeylCocycle.sphericalBasisVec =
        WeylCocycle.sphericalBasisVec := by
  have heval_sl3 :
      weylGindikinKarpelevichFactor WeylCocycle.sl3RootPairing WeylCocycle.sl3Base
          (3 : ℂ) (WeylCocycle.weightZPowCorootEval WeylCocycle.sl3RootPairing (1 / 2 : ℂ))
          WeylCocycle.sl3Longest (![1, 1] : Fin 2 → ℤ) = (275 / 81 : ℂ) := by
    rw [weylGindikinKarpelevichFactor_eq_gkWeylProduct,
      show (3 : ℂ)⁻¹ = (1 / 3 : ℂ) by norm_num]
    exact WeylCocycle.gkWeylProduct_sl3Longest_eval
  refine ⟨heval_sl3, ?_⟩
  have hv0 : WeylCocycle.sphericalBasisVec 0 = 1 := rfl
  have hv1 : WeylCocycle.sphericalBasisVec 1 = 0 := rfl
  have hMsph :
      WeylCocycle.twoKTypeIntertwining WeylCocycle.sl3RootPairing WeylCocycle.sl3Base
          (fun _ ↦ (3 : ℂ)⁻¹)
          (WeylCocycle.weightZPowCorootEval WeylCocycle.sl3RootPairing (1 / 2 : ℂ))
          WeylCocycle.sl3Longest (![1, 1] : Fin 2 → ℤ) WeylCocycle.sphericalBasisVec =
        weylGindikinKarpelevichFactor WeylCocycle.sl3RootPairing WeylCocycle.sl3Base
            (3 : ℂ) (WeylCocycle.weightZPowCorootEval WeylCocycle.sl3RootPairing (1 / 2 : ℂ))
            WeylCocycle.sl3Longest (![1, 1] : Fin 2 → ℤ) •
          WeylCocycle.sphericalBasisVec := by
    ext k
    fin_cases k
    · change WeylCocycle.twoKTypeIntertwining WeylCocycle.sl3RootPairing WeylCocycle.sl3Base
          (fun _ ↦ (3 : ℂ)⁻¹)
          (WeylCocycle.weightZPowCorootEval WeylCocycle.sl3RootPairing (1 / 2 : ℂ))
          WeylCocycle.sl3Longest (![1, 1] : Fin 2 → ℤ) WeylCocycle.sphericalBasisVec 0 =
        (weylGindikinKarpelevichFactor WeylCocycle.sl3RootPairing WeylCocycle.sl3Base
            (3 : ℂ) (WeylCocycle.weightZPowCorootEval WeylCocycle.sl3RootPairing (1 / 2 : ℂ))
            WeylCocycle.sl3Longest (![1, 1] : Fin 2 → ℤ) •
          WeylCocycle.sphericalBasisVec) 0
      rw [WeylCocycle.twoKTypeIntertwining_apply_zero, hv0, mul_one,
        Pi.smul_apply, smul_eq_mul, hv0, mul_one, weylGindikinKarpelevichFactor_eq_gkWeylProduct]
    · change WeylCocycle.twoKTypeIntertwining WeylCocycle.sl3RootPairing WeylCocycle.sl3Base
          (fun _ ↦ (3 : ℂ)⁻¹)
          (WeylCocycle.weightZPowCorootEval WeylCocycle.sl3RootPairing (1 / 2 : ℂ))
          WeylCocycle.sl3Longest (![1, 1] : Fin 2 → ℤ) WeylCocycle.sphericalBasisVec 1 =
        (weylGindikinKarpelevichFactor WeylCocycle.sl3RootPairing WeylCocycle.sl3Base
            (3 : ℂ) (WeylCocycle.weightZPowCorootEval WeylCocycle.sl3RootPairing (1 / 2 : ℂ))
            WeylCocycle.sl3Longest (![1, 1] : Fin 2 → ℤ) •
          WeylCocycle.sphericalBasisVec) 1
      rw [WeylCocycle.twoKTypeIntertwining_apply_one, hv1, mul_zero,
        Pi.smul_apply, smul_eq_mul, hv1, mul_zero]
  have hnum : ∀ α ∈ WeylCocycle.weylInversionFinset WeylCocycle.sl3RootPairing
      WeylCocycle.sl3Base WeylCocycle.sl3Longest,
      WeylCocycle.weightZPowCorootEval WeylCocycle.sl3RootPairing (1 / 2 : ℂ)
        (![1, 1] : Fin 2 → ℤ) α ≠ (3 : ℂ) :=
    fun _ _ ↦ sl3_half_zpow_ne_three
  have hden : ∀ α ∈ WeylCocycle.weylInversionFinset WeylCocycle.sl3RootPairing
      WeylCocycle.sl3Base WeylCocycle.sl3Longest,
      WeylCocycle.weightZPowCorootEval WeylCocycle.sl3RootPairing (1 / 2 : ℂ)
        (![1, 1] : Fin 2 → ℤ) α ≠ (1 : ℂ) :=
    fun α _ h1 ↦ sl3_half_zpow_ne_one (sl3_coroot_regular_ones α) h1
  exact normalizedIntertwining_spherical_fixed_of_regular WeylCocycle.sl3RootPairing
    WeylCocycle.sl3Base (3 : ℂ)
    (WeylCocycle.weightZPowCorootEval WeylCocycle.sl3RootPairing (1 / 2 : ℂ))
    (WeylCocycle.twoKTypeIntertwining WeylCocycle.sl3RootPairing WeylCocycle.sl3Base
      (fun _ ↦ (3 : ℂ)⁻¹)
      (WeylCocycle.weightZPowCorootEval WeylCocycle.sl3RootPairing (1 / 2 : ℂ)))
    (fun _ ↦ WeylCocycle.sphericalBasisVec) hMsph (by norm_num) hnum hden

-- Concrete two-root non-degeneracy witness for `gindikinKarpelevichFactor_ne_zero` and
-- `gindikinKarpelevichFactor_mul_inv` on `I = {0, 1}`.
example :
    let I : Finset (Fin 2) := {0, 1}
    let χ : Fin 2 → ℂ := ![1 / 2, 1 / 4]
    gindikinKarpelevichFactor I 3 χ = (55 / 27 : ℂ) ∧
      gindikinKarpelevichFactor I 3 χ ≠ 0 ∧
      (∏ α ∈ I, (1 - χ α) * (1 - (χ α)⁻¹)) ≠ 0 := by
  have h01 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have hval : gindikinKarpelevichFactor ({0, 1} : Finset (Fin 2)) 3 ![1 / 2, 1 / 4] =
      (55 / 27 : ℂ) := by
    rw [gindikinKarpelevichFactor_insert h01, gindikinKarpelevichFactor_singleton]
    norm_num
  refine ⟨hval, ?_, ?_⟩
  · exact gindikinKarpelevichFactor_ne_zero (by norm_num)
      (fun α _ ↦ by fin_cases α <;> norm_num) (fun α _ ↦ by fin_cases α <;> norm_num)
  · exact (gindikinKarpelevichFactor_mul_inv (I := {0, 1}) (q := 3) (χ := ![1 / 2, 1 / 4])
      (by norm_num) (fun α _ ↦ by fin_cases α <;> norm_num)
      (fun α _ ↦ by fin_cases α <;> norm_num)).right.right

-- Pole boundary sharpness: when `χ α = 1`, totalized Lean division returns `0`, breaking
-- denominator clearing `c(I, q, χ) * ∏ (1 - χ α) = ∏ (1 - q⁻¹ * χ α)`.
example :
    let I : Finset (Fin 1) := {0}
    let χ : Fin 1 → ℂ := fun _ ↦ 1
    gindikinKarpelevichFactor I 3 χ = 0 ∧
      gindikinKarpelevichFactor I 3 χ * (∏ α ∈ I, (1 - χ α)) ≠ ∏ α ∈ I, (1 - (3 : ℂ)⁻¹ * χ α) := by
  simp only [gindikinKarpelevichFactor_singleton, Finset.prod_singleton, sub_self, div_zero,
    zero_mul, mul_one]
  refine ⟨trivial, ?_⟩
  norm_num

-- Zero-residue boundary sharpness: when `q = 0`, `q⁻¹ = 0` gives `c({0}, 0, χ) = -1` and
-- `c * c⁻¹ = 1`, whereas the `q`-cleared Plancherel denominator vanishes and yields `0 ≠ 1`.
example :
    let I : Finset (Fin 1) := {0}
    let q : ℂ := 0
    let χ : Fin 1 → ℂ := fun _ ↦ 2
    gindikinKarpelevichFactor I q χ = -1 ∧
      gindikinKarpelevichFactor I q χ * gindikinKarpelevichFactor I q (fun α ↦ (χ α)⁻¹) ≠
        (∏ α ∈ I, (q ^ 2 - q * (χ α + (χ α)⁻¹) + 1)) /
          (q ^ (2 * I.card) * ∏ α ∈ I, (2 - (χ α + (χ α)⁻¹))) := by
  simp only [gindikinKarpelevichFactor_singleton, Finset.prod_singleton, Finset.card_singleton,
    inv_zero, zero_mul, sub_zero]
  constructor
  · norm_num
  · norm_num

end Examples

end PaperLib.AutomorphicForm

end
