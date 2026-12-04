/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Diagonal Dual Pairings, Evaluation Bases, and Intertwined Linear Equivalences

This module develops an explicit diagonal-pairing criterion certifying that a linear map
$\psi : U^\vee \to_K W$ from a dual vector space to a primal vector space is an isomorphism,
together with bijectivity invariance across intertwined homomorphisms and vanishing criteria for
canonical submodule-to-quotient compositions:

1. Over any commutative semiring `R`, bijectivity invariance and induced linear equivalences for
   dual-to-primal `R`-linear maps intertwined by `R`-linear equivalences on domain duals and
   codomains (`PaperLib.Module.Dual.bijective_of_intertwined_iff`,
   `PaperLib.Module.Dual.intertwinedEquivOfBijective`).
2. Over any ring `R`, the canonical submodule-to-quotient composite homomorphism
   `PaperLib.Submodule.compositeQuotMap` ($S_1 \hookrightarrow V \twoheadrightarrow V / S_2$),
   its kernel and vanishing characterizations (`PaperLib.Submodule.ker_compositeQuotMap`,
   `PaperLib.Submodule.map_ker_compositeQuotMap`,
   `PaperLib.Submodule.compositeQuotMap_eq_zero_iff_le`), and over any division ring `K`, diagonal
   vanishing on injective families of equidimensional subspaces of a finite-dimensional vector
   space (`PaperLib.Submodule.compositeQuotMap_eq_zero_iff`,
   `PaperLib.Submodule.compositeQuotMap_ne_zero_of_ne`).
3. Over any field `K` and finite index type `ι`, the `Prop`-valued mixin class
   `PaperLib.Module.Dual.IsDiagonalDualPairing` certifying $\dim_K U = \dim_K W = |\iota|$ and
   $\mathrm{ev}_B(j)(\psi(\mathrm{ev}_A(i))) \ne 0 \iff i = j$, linear independence of evaluation
   families, dual evaluation bases via Mathlib's `basisOfLinearIndependentOfCardEqFinrank'`,
   coordinate extraction formulas, bijectivity, the induced linear equivalence
   `PaperLib.Module.Dual.diagonalPairingLinearEquiv`, and the subspace-quotient criterion
   `PaperLib.Module.Dual.isDiagonalDualPairing_of_compositeQuotMap`.
4. Over any field `K`, bijectivity, finite-dimensionality, and dimension transfer across
   intertwined diagonal dual pairings (`PaperLib.Module.Dual.bijective_of_intertwined_diagonal`,
   `PaperLib.Module.Dual.intertwinedLinearEquiv`), together with bijectivity transfer and induced
   linear equivalences along injective dual-space restrictions
   (`PaperLib.Module.Dual.bijective_of_injective_intertwined`,
   `PaperLib.Module.Dual.bijective_of_injective_intertwined_diagonal`,
   `PaperLib.Module.Dual.restrictedLinearEquiv`).

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Module.Dual.intertwinedEquivOfBijective`: bundled `R`-linear equivalence
  `Module.Dual R U ≃ₗ[R] W` induced by intertwining with a bijective map.
* `PaperLib.Submodule.compositeQuotMap`: canonical composite map `S₁ →ₗ[R] V ⧸ S₂`.
* `PaperLib.Module.Dual.IsDiagonalDualPairing`: `Prop`-valued mixin class certifying a diagonal
  dual pairing on finite-dimensional vector spaces over a field `K`.
* `PaperLib.Module.Dual.IsDiagonalDualPairing.dualBasisLeft`,
  `PaperLib.Module.Dual.IsDiagonalDualPairing.dualBasisRight`: dual evaluation bases of
  `Module.Dual K U` and `Module.Dual K W`.
* `PaperLib.Module.Dual.diagonalPairingLinearEquiv`,
  `PaperLib.Module.Dual.intertwinedLinearEquiv`,
  `PaperLib.Module.Dual.restrictedLinearEquiv`: bundled `K`-linear equivalences
  `Module.Dual K U ≃ₗ[K] W` from diagonal dual pairings, intertwined pairings, and injective
  restrictions.

## Main results

* `PaperLib.Module.Dual.bijective_of_intertwined_iff`: bijectivity invariance across intertwined
  dual-to-primal `R`-linear maps.
* `PaperLib.Submodule.ker_compositeQuotMap`, `PaperLib.Submodule.map_ker_compositeQuotMap`,
  `PaperLib.Submodule.compositeQuotMap_eq_zero_iff_le`,
  `PaperLib.Submodule.compositeQuotMap_eq_zero_iff`,
  `PaperLib.Submodule.compositeQuotMap_ne_zero_of_ne`: kernel and vanishing characterizations of
  `PaperLib.Submodule.compositeQuotMap`.
* `PaperLib.Module.Dual.isDiagonalDualPairing_iff`,
  `PaperLib.Module.Dual.isDiagonalDualPairing_fin_iff`,
  `PaperLib.Module.Dual.isDiagonalDualPairing_of_factored_eval`,
  `PaperLib.Module.Dual.linearIndependent_left_of_isDiagonalDualPairing`,
  `PaperLib.Module.Dual.linearIndependent_right_of_isDiagonalDualPairing`,
  `PaperLib.Module.Dual.IsDiagonalDualPairing.eval_eq_repr_mul`,
  `PaperLib.Module.Dual.IsDiagonalDualPairing.apply_eq_repr_mul`,
  `PaperLib.Module.Dual.bijective_of_isDiagonalDualPairing`,
  `PaperLib.Module.Dual.isDiagonalDualPairing_of_compositeQuotMap`: characterizations, linear
  independence, coordinate extraction, bijectivity, and subspace-quotient criterion for diagonal
  dual pairings.
* `PaperLib.Module.Dual.bijective_of_intertwined_diagonal`,
  `PaperLib.Module.Dual.finiteDimensional_left_of_intertwined_diagonal`,
  `PaperLib.Module.Dual.finiteDimensional_right_of_intertwined_diagonal`,
  `PaperLib.Module.Dual.finrank_left_of_intertwined_diagonal`,
  `PaperLib.Module.Dual.finrank_right_of_intertwined_diagonal`,
  `PaperLib.Module.Dual.finrank_eq_of_intertwined_diagonal`,
  `PaperLib.Module.Dual.bijective_of_injective_intertwined`,
  `PaperLib.Module.Dual.bijective_of_injective_intertwined_diagonal`: bijectivity and dimension
  transfer under intertwined diagonal pairings and injective dual restrictions.

## References

* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Elements of Mathematics, Ch. II
  (Linear Algebra), §§2, 7, ISBN 3-540-64243-9, Zbl 0904.00001.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Graduate Texts in Mathematics, Ch. III & Ch.
  XIII, Sections 1–5, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [S. Axler, *Linear algebra done right*][axler2024] (2024), Undergraduate Texts in Mathematics, Ch.
  3, Section 3F (Duality), ISBN 978-3-031-41025-3.

## Tags

dual space, diagonal pairing, evaluation basis, submodule quotient, linear equivalence
-/

public section

namespace PaperLib

/-! ### Section 1: Intertwined Dual Homomorphisms -/

namespace Module.Dual

section IntertwinedDualMaps

variable {R U W U' W' : Type*} [CommSemiring R]
  [AddCommMonoid U] [Module R U] [AddCommMonoid W] [Module R W]
  [AddCommMonoid U'] [Module R U'] [AddCommMonoid W'] [Module R W']

/-- Over a commutative semiring `R`, if `R`-linear equivalences
`ΦU : Module.Dual R U ≃ₗ[R] Module.Dual R U'` and `ΦW : W ≃ₗ[R] W'` intertwine `R`-linear maps
`ψ : Module.Dual R U →ₗ[R] W` and `ψ' : Module.Dual R U' →ₗ[R] W'` via
`ψ' (ΦU f) = ΦW (ψ f)`, then `ψ` is bijective if and only if `ψ'` is bijective. -/
theorem bijective_of_intertwined_iff
    (ΦU : Module.Dual R U ≃ₗ[R] Module.Dual R U') (ΦW : W ≃ₗ[R] W')
    (ψ : Module.Dual R U →ₗ[R] W) (ψ' : Module.Dual R U' →ₗ[R] W')
    (hcomm : ∀ f, ψ' (ΦU f) = ΦW (ψ f)) :
    Function.Bijective ψ ↔ Function.Bijective ψ' := by
  refine ⟨fun hψ ↦ ?_, fun hψ' ↦ ?_⟩
  · have heq : (ψ' : Module.Dual R U' → W') = ΦW ∘ ψ ∘ ΦU.symm :=
      funext fun g ↦ by simp [← hcomm]
    exact heq ▸ ΦW.bijective.comp (hψ.comp ΦU.symm.bijective)
  · have heq : (ψ : Module.Dual R U → W) = ΦW.symm ∘ ψ' ∘ ΦU :=
      funext fun f ↦ by simp [hcomm]
    exact heq ▸ ΦW.symm.bijective.comp (hψ'.comp ΦU.bijective)

/-- Bundled `R`-linear equivalence `Module.Dual R U ≃ₗ[R] W` induced over a commutative semiring `R`
when `ψ : Module.Dual R U →ₗ[R] W` is intertwined via `(ΦU, ΦW)` with a bijective `R`-linear map
`ψ' : Module.Dual R U' →ₗ[R] W'`. -/
@[expose] noncomputable def intertwinedEquivOfBijective
    (ΦU : Module.Dual R U ≃ₗ[R] Module.Dual R U') (ΦW : W ≃ₗ[R] W')
    (ψ : Module.Dual R U →ₗ[R] W) (ψ' : Module.Dual R U' →ₗ[R] W')
    (hcomm : ∀ f, ψ' (ΦU f) = ΦW (ψ f)) (hψ' : Function.Bijective ψ') :
    Module.Dual R U ≃ₗ[R] W :=
  LinearEquiv.ofBijective ψ ((bijective_of_intertwined_iff ΦU ΦW ψ ψ' hcomm).mpr hψ')

/-- Evaluating `PaperLib.Module.Dual.intertwinedEquivOfBijective` at `f : Module.Dual R U` yields
`ψ f`. -/
@[simp, grind =]
theorem intertwinedEquivOfBijective_apply
    (ΦU : Module.Dual R U ≃ₗ[R] Module.Dual R U') (ΦW : W ≃ₗ[R] W')
    (ψ : Module.Dual R U →ₗ[R] W) (ψ' : Module.Dual R U' →ₗ[R] W')
    (hcomm : ∀ f, ψ' (ΦU f) = ΦW (ψ f)) (hψ' : Function.Bijective ψ')
    (f : Module.Dual R U) :
    intertwinedEquivOfBijective ΦU ΦW ψ ψ' hcomm hψ' f = ψ f :=
  rfl

/-- The underlying linear map of `PaperLib.Module.Dual.intertwinedEquivOfBijective` is `ψ`. -/
@[simp, grind =]
theorem intertwinedEquivOfBijective_toLinearMap
    (ΦU : Module.Dual R U ≃ₗ[R] Module.Dual R U') (ΦW : W ≃ₗ[R] W')
    (ψ : Module.Dual R U →ₗ[R] W) (ψ' : Module.Dual R U' →ₗ[R] W')
    (hcomm : ∀ f, ψ' (ΦU f) = ΦW (ψ f)) (hψ' : Function.Bijective ψ') :
    (intertwinedEquivOfBijective ΦU ΦW ψ ψ' hcomm hψ').toLinearMap = ψ := by
  ext
  rfl

/-- Applying the inverse of `PaperLib.Module.Dual.intertwinedEquivOfBijective` to `ψ f` recovers
`f`. -/
@[simp, grind =]
theorem intertwinedEquivOfBijective_symm_apply_apply
    (ΦU : Module.Dual R U ≃ₗ[R] Module.Dual R U') (ΦW : W ≃ₗ[R] W')
    (ψ : Module.Dual R U →ₗ[R] W) (ψ' : Module.Dual R U' →ₗ[R] W')
    (hcomm : ∀ f, ψ' (ΦU f) = ΦW (ψ f)) (hψ' : Function.Bijective ψ')
    (f : Module.Dual R U) :
    (intertwinedEquivOfBijective ΦU ΦW ψ ψ' hcomm hψ').symm (ψ f) = f :=
  (intertwinedEquivOfBijective ΦU ΦW ψ ψ' hcomm hψ').symm_apply_apply f

/-- Applying `ψ` after the inverse of `PaperLib.Module.Dual.intertwinedEquivOfBijective` recovers
`w`. -/
@[simp, grind =]
theorem apply_intertwinedEquivOfBijective_symm_apply
    (ΦU : Module.Dual R U ≃ₗ[R] Module.Dual R U') (ΦW : W ≃ₗ[R] W')
    (ψ : Module.Dual R U →ₗ[R] W) (ψ' : Module.Dual R U' →ₗ[R] W')
    (hcomm : ∀ f, ψ' (ΦU f) = ΦW (ψ f)) (hψ' : Function.Bijective ψ')
    (w : W) :
    ψ ((intertwinedEquivOfBijective ΦU ΦW ψ ψ' hcomm hψ').symm w) = w :=
  (intertwinedEquivOfBijective ΦU ΦW ψ ψ' hcomm hψ').apply_symm_apply w

end IntertwinedDualMaps

end Module.Dual

/-! ### Section 2: Canonical Submodule-to-Quotient Composite Map -/

namespace Submodule

section Ring

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]

/-- Given submodules `S₁, S₂ : Submodule R V` of a left `R`-module `V` over a ring `R`, the
canonical composite `R`-linear map `S₁ →ₗ[R] V ⧸ S₂` given by `Submodule.subtype` followed by
`Submodule.mkQ`. -/
@[expose] def compositeQuotMap (S₁ S₂ : Submodule R V) : S₁ →ₗ[R] V ⧸ S₂ :=
  S₂.mkQ ∘ₗ S₁.subtype

/-- Evaluating `PaperLib.Submodule.compositeQuotMap` at `x : S₁` projects `x` modulo `S₂`. -/
@[simp, grind =]
theorem compositeQuotMap_apply (S₁ S₂ : Submodule R V) (x : S₁) :
    compositeQuotMap S₁ S₂ x = S₂.mkQ x :=
  rfl

/-- Over any ring `R`, the kernel of `PaperLib.Submodule.compositeQuotMap` `S₁ →ₗ[R] V ⧸ S₂` is
the preimage `S₂.comap S₁.subtype`. -/
@[simp, grind =]
theorem ker_compositeQuotMap (S₁ S₂ : Submodule R V) :
    LinearMap.ker (compositeQuotMap S₁ S₂) = S₂.comap S₁.subtype := by
  change LinearMap.ker (S₂.mkQ ∘ₗ S₁.subtype) = S₂.comap S₁.subtype
  rw [LinearMap.ker_comp, _root_.Submodule.ker_mkQ]

/-- Mapping the kernel of `PaperLib.Submodule.compositeQuotMap` into `V` via `Submodule.subtype`
yields the intersection `S₁ ⊓ S₂`. -/
theorem map_ker_compositeQuotMap (S₁ S₂ : Submodule R V) :
    (LinearMap.ker (compositeQuotMap S₁ S₂)).map S₁.subtype = S₁ ⊓ S₂ := by
  rw [ker_compositeQuotMap, _root_.Submodule.map_comap_subtype, inf_comm]

/-- Over any ring `R`, the canonical composite quotient map `S₁ →ₗ[R] V ⧸ S₂` vanishes if and
only if `S₁ ≤ S₂`. -/
@[simp, grind =]
theorem compositeQuotMap_eq_zero_iff_le (S₁ S₂ : Submodule R V) :
    compositeQuotMap S₁ S₂ = 0 ↔ S₁ ≤ S₂ := by
  refine ⟨fun hzero x hx ↦ ?_, fun hle ↦ ?_⟩
  · exact (_root_.Submodule.Quotient.mk_eq_zero S₂).mp (LinearMap.congr_fun hzero ⟨x, hx⟩)
  · ext ⟨x, hx⟩
    exact (_root_.Submodule.Quotient.mk_eq_zero S₂).mpr (hle hx)

end Ring

section DivisionRing

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- For an injective family `S : ι → Submodule K V` of subspaces of equal dimension `l` in a
finite-dimensional left `K`-vector space `V` over a division ring `K`, the canonical composite
quotient map `S i →ₗ[K] V ⧸ S j` vanishes if and only if `i = j`. -/
theorem compositeQuotMap_eq_zero_iff {ι : Type*} {l : ℕ} {S : ι → _root_.Submodule K V}
    (hinj : Function.Injective S) (hdim : ∀ i : ι, Module.finrank K ↥(S i) = l) (i j : ι) :
    compositeQuotMap (S i) (S j) = 0 ↔ i = j := by
  rw [compositeQuotMap_eq_zero_iff_le]
  exact ⟨fun hle ↦ hinj (_root_.Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim i, hdim j])),
    fun hij ↦ hij ▸ le_rfl⟩

/-- For distinct indices `i ≠ j` in an injective family of `l`-dimensional subspaces of a
finite-dimensional left `K`-vector space `V` over a division ring `K`, the canonical composite
quotient map `S i →ₗ[K] V ⧸ S j` is nonzero. -/
theorem compositeQuotMap_ne_zero_of_ne {ι : Type*} {l : ℕ} {S : ι → _root_.Submodule K V}
    (hinj : Function.Injective S) (hdim : ∀ i : ι, Module.finrank K ↥(S i) = l)
    {i j : ι} (hne : i ≠ j) :
    compositeQuotMap (S i) (S j) ≠ 0 :=
  mt (compositeQuotMap_eq_zero_iff hinj hdim i j).mp hne

end DivisionRing

end Submodule

/-! ### Section 3: Diagonal Dual Pairings and Evaluation Bases -/

namespace Module.Dual

section DiagonalPairing

variable {K U W : Type*} [Field K] [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]

/-- A `Prop`-valued mixin class asserting that `ι`-indexed families of linear functionals
`evA : ι → Module.Dual K U` and `evB : ι → Module.Dual K W` together with a `K`-linear map
`sd : Module.Dual K U →ₗ[K] W` form a diagonal dual pairing over a field `K`: both `U` and `W`
are finite-dimensional over `K` with `Module.finrank K U = Module.finrank K W = Fintype.card ι`,
and `evB j (sd (evA i)) ≠ 0 ↔ i = j` for all `i, j : ι`. -/
class IsDiagonalDualPairing {ι : Type*} [Fintype ι] (evA : ι → Module.Dual K U)
    (evB : ι → Module.Dual K W) (sd : Module.Dual K U →ₗ[K] W) : Prop where
  /-- Finite-dimensionality of `U` over `K`. -/
  finiteDimensional_left : FiniteDimensional K U
  /-- Finite-dimensionality of `W` over `K`. -/
  finiteDimensional_right : FiniteDimensional K W
  /-- Dimension identity `Module.finrank K U = Fintype.card ι`. -/
  finrank_left : Module.finrank K U = Fintype.card ι
  /-- Dimension identity `Module.finrank K W = Fintype.card ι`. -/
  finrank_right : Module.finrank K W = Fintype.card ι
  /-- Diagonal nonvanishing `evB j (sd (evA i)) ≠ 0 ↔ i = j`. -/
  eval_ne_zero_iff : ∀ i j : ι, evB j (sd (evA i)) ≠ 0 ↔ i = j

/-- Characterization of `PaperLib.Module.Dual.IsDiagonalDualPairing` as the conjunction of its
defining conditions. -/
@[grind =]
theorem isDiagonalDualPairing_iff {ι : Type*} [Fintype ι] (evA : ι → Module.Dual K U)
    (evB : ι → Module.Dual K W) (sd : Module.Dual K U →ₗ[K] W) :
    IsDiagonalDualPairing evA evB sd ↔
      FiniteDimensional K U ∧ FiniteDimensional K W ∧
        Module.finrank K U = Fintype.card ι ∧ Module.finrank K W = Fintype.card ι ∧
        ∀ i j : ι, evB j (sd (evA i)) ≠ 0 ↔ i = j :=
  ⟨fun h ↦ ⟨h.finiteDimensional_left, h.finiteDimensional_right, h.finrank_left,
      h.finrank_right, h.eval_ne_zero_iff⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Specialization of `PaperLib.Module.Dual.isDiagonalDualPairing_iff` to `Fin q`, characterizing
a diagonal dual pairing of size `q : ℕ`. -/
theorem isDiagonalDualPairing_fin_iff {q : ℕ} (evA : Fin q → Module.Dual K U)
    (evB : Fin q → Module.Dual K W) (sd : Module.Dual K U →ₗ[K] W) :
    IsDiagonalDualPairing evA evB sd ↔
      FiniteDimensional K U ∧ FiniteDimensional K W ∧
        Module.finrank K U = q ∧ Module.finrank K W = q ∧
        ∀ i j : Fin q, evB j (sd (evA i)) ≠ 0 ↔ i = j := by
  rw [isDiagonalDualPairing_iff, Fintype.card_fin]

section PairingProperties

variable {ι : Type*} [Fintype ι] {evA : ι → Module.Dual K U} {evB : ι → Module.Dual K W}
  {sd : Module.Dual K U →ₗ[K] W}

/-- Diagonal entries `evB i (sd (evA i))` in a diagonal dual pairing are nonzero. -/
theorem IsDiagonalDualPairing.eval_diag_ne_zero
    (h : IsDiagonalDualPairing evA evB sd) (i : ι) :
    evB i (sd (evA i)) ≠ 0 :=
  (h.eval_ne_zero_iff i i).mpr rfl

/-- Off-diagonal entries `evB j (sd (evA i))` for `i ≠ j` in a diagonal dual pairing vanish. -/
theorem IsDiagonalDualPairing.eval_eq_zero_of_ne
    (h : IsDiagonalDualPairing evA evB sd) {i j : ι} (hij : i ≠ j) :
    evB j (sd (evA i)) = 0 :=
  not_ne_iff.mp (mt (h.eval_ne_zero_iff i j).mp hij)

/-- Factored-entry criterion: if `U` and `W` are finite-dimensional over `K` with
`Module.finrank K U = Fintype.card ι` and `Module.finrank K W = Fintype.card ι`, and
`evB j (sd (evA i)) = Δ i j * θ i j` with `Δ i j ≠ 0 ↔ i = j` and `θ i j ≠ 0` for all `i, j : ι`,
then `(evA, evB, sd)` is a diagonal dual pairing. -/
theorem isDiagonalDualPairing_of_factored_eval [FiniteDimensional K U] [FiniteDimensional K W]
    (evA : ι → Module.Dual K U) (evB : ι → Module.Dual K W) (sd : Module.Dual K U →ₗ[K] W)
    (hU : Module.finrank K U = Fintype.card ι) (hW : Module.finrank K W = Fintype.card ι)
    (Δ θ : ι → ι → K)
    (hentry : ∀ i j, evB j (sd (evA i)) = Δ i j * θ i j)
    (hΔ : ∀ i j, Δ i j ≠ 0 ↔ i = j) (hθ : ∀ i j, θ i j ≠ 0) :
    IsDiagonalDualPairing evA evB sd where
  finiteDimensional_left := inferInstance
  finiteDimensional_right := inferInstance
  finrank_left := hU
  finrank_right := hW
  eval_ne_zero_iff i j := by
    rw [hentry i j, mul_ne_zero_iff, and_iff_left (hθ i j)]
    exact hΔ i j

private lemma eval_sum_smul_left (h : IsDiagonalDualPairing evA evB sd)
    (c : ι → K) (j : ι) :
    evB j (sd (∑ i : ι, c i • evA i)) = c j * evB j (sd (evA j)) := by
  rw [map_sum, map_sum, Finset.sum_eq_single j
    (fun i _ hij ↦ by rw [map_smul, map_smul, h.eval_eq_zero_of_ne hij, smul_zero])
    (fun hj ↦ absurd (Finset.mem_univ j) hj)]
  rw [map_smul, map_smul, smul_eq_mul]

private lemma eval_sum_smul_right (h : IsDiagonalDualPairing evA evB sd)
    (c : ι → K) (i : ι) :
    (∑ j : ι, c j • evB j) (sd (evA i)) = c i * evB i (sd (evA i)) := by
  rw [LinearMap.sum_apply, Finset.sum_eq_single i
    (fun j _ hji ↦ by rw [LinearMap.smul_apply, h.eval_eq_zero_of_ne hji.symm, smul_zero])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  rw [LinearMap.smul_apply, smul_eq_mul]

/-- In any diagonal dual pairing indexed by `ι`, the left evaluation family
`evA : ι → Module.Dual K U` is `K`-linearly independent in `Module.Dual K U`. -/
theorem linearIndependent_left_of_isDiagonalDualPairing (h : IsDiagonalDualPairing evA evB sd) :
    LinearIndependent K evA := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have happly : evB j (sd (∑ i : ι, c i • evA i)) = 0 := by rw [hc, map_zero, map_zero]
  rw [eval_sum_smul_left h] at happly
  exact (mul_eq_zero.mp happly).resolve_right (h.eval_diag_ne_zero j)

/-- In any diagonal dual pairing indexed by `ι`, the right evaluation family
`evB : ι → Module.Dual K W` is `K`-linearly independent in `Module.Dual K W`. -/
theorem linearIndependent_right_of_isDiagonalDualPairing (h : IsDiagonalDualPairing evA evB sd) :
    LinearIndependent K evB := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have happly : (∑ j : ι, c j • evB j) (sd (evA i)) = 0 := by rw [hc, LinearMap.zero_apply]
  rw [eval_sum_smul_right h] at happly
  exact (mul_eq_zero.mp happly).resolve_right (h.eval_diag_ne_zero i)

/-- In a diagonal dual pairing indexed by `ι`, the left evaluation functionals `evA` form a
`K`-basis of `Module.Dual K U`. -/
noncomputable def IsDiagonalDualPairing.dualBasisLeft
    (h : IsDiagonalDualPairing evA evB sd) :
    Module.Basis ι K (Module.Dual K U) :=
  have := h.finiteDimensional_left
  basisOfLinearIndependentOfCardEqFinrank' evA
    (linearIndependent_left_of_isDiagonalDualPairing h)
    (by rw [Subspace.dual_finrank_eq, h.finrank_left])

/-- Evaluating `PaperLib.Module.Dual.IsDiagonalDualPairing.dualBasisLeft` at `i : ι` yields
`evA i`. -/
@[simp, grind =]
theorem IsDiagonalDualPairing.dualBasisLeft_apply (h : IsDiagonalDualPairing evA evB sd) (i : ι) :
    h.dualBasisLeft i = evA i := by
  have := h.finiteDimensional_left
  simp [dualBasisLeft]

/-- In a diagonal dual pairing indexed by `ι`, the right evaluation functionals `evB` form a
`K`-basis of `Module.Dual K W`. -/
noncomputable def IsDiagonalDualPairing.dualBasisRight
    (h : IsDiagonalDualPairing evA evB sd) :
    Module.Basis ι K (Module.Dual K W) :=
  have := h.finiteDimensional_right
  basisOfLinearIndependentOfCardEqFinrank' evB
    (linearIndependent_right_of_isDiagonalDualPairing h)
    (by rw [Subspace.dual_finrank_eq, h.finrank_right])

/-- Evaluating `PaperLib.Module.Dual.IsDiagonalDualPairing.dualBasisRight` at `j : ι` yields
`evB j`. -/
@[simp, grind =]
theorem IsDiagonalDualPairing.dualBasisRight_apply (h : IsDiagonalDualPairing evA evB sd) (j : ι) :
    h.dualBasisRight j = evB j := by
  have := h.finiteDimensional_right
  simp [dualBasisRight]

/-- Evaluating `evB j` on `sd f` isolates the `j`-th coordinate of `f : Module.Dual K U` in
`PaperLib.Module.Dual.IsDiagonalDualPairing.dualBasisLeft`, scaled by the diagonal entry
`evB j (sd (evA j))`. -/
theorem IsDiagonalDualPairing.eval_eq_repr_mul (h : IsDiagonalDualPairing evA evB sd)
    (f : Module.Dual K U) (j : ι) :
    evB j (sd f) = h.dualBasisLeft.repr f j * evB j (sd (evA j)) := by
  conv_lhs => rw [← h.dualBasisLeft.sum_repr f]
  simp only [h.dualBasisLeft_apply]
  exact eval_sum_smul_left h (fun i ↦ h.dualBasisLeft.repr f i) j

/-- Evaluating `ϕ : Module.Dual K W` on `sd (evA i)` isolates the `i`-th coordinate of `ϕ` in
`PaperLib.Module.Dual.IsDiagonalDualPairing.dualBasisRight`, scaled by the diagonal entry
`evB i (sd (evA i))`. -/
theorem IsDiagonalDualPairing.apply_eq_repr_mul (h : IsDiagonalDualPairing evA evB sd)
    (ϕ : Module.Dual K W) (i : ι) :
    ϕ (sd (evA i)) = h.dualBasisRight.repr ϕ i * evB i (sd (evA i)) := by
  conv_lhs => rw [← h.dualBasisRight.sum_repr ϕ]
  simp only [h.dualBasisRight_apply]
  exact eval_sum_smul_right h (fun j ↦ h.dualBasisRight.repr ϕ j) i

/-- In any diagonal dual pairing indexed by `ι`, the map `sd : Module.Dual K U →ₗ[K] W` is
bijective. -/
theorem bijective_of_isDiagonalDualPairing (h : IsDiagonalDualPairing evA evB sd) :
    Function.Bijective sd := by
  have := h.finiteDimensional_left
  have := h.finiteDimensional_right
  have hinj : Function.Injective sd := by
    rw [← LinearMap.ker_eq_bot, _root_.Submodule.eq_bot_iff]
    intro f hf
    apply h.dualBasisLeft.repr.injective
    ext j
    have hzero : evB j (sd f) = 0 := by rw [LinearMap.mem_ker.mp hf, map_zero]
    rw [h.eval_eq_repr_mul] at hzero
    simpa using (mul_eq_zero.mp hzero).resolve_right (h.eval_diag_ne_zero j)
  have hdim : Module.finrank K (Module.Dual K U) = Module.finrank K W := by
    rw [Subspace.dual_finrank_eq, h.finrank_left, h.finrank_right]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

/-- Canonical `K`-linear equivalence `Module.Dual K U ≃ₗ[K] W` induced by a diagonal dual
pairing. -/
@[expose] noncomputable def diagonalPairingLinearEquiv (sd : Module.Dual K U →ₗ[K] W)
    (h : IsDiagonalDualPairing evA evB sd) : Module.Dual K U ≃ₗ[K] W :=
  LinearEquiv.ofBijective sd (bijective_of_isDiagonalDualPairing h)

/-- Evaluating `PaperLib.Module.Dual.diagonalPairingLinearEquiv` at `f : Module.Dual K U` yields
`sd f`. -/
@[simp, grind =]
theorem diagonalPairingLinearEquiv_apply (sd : Module.Dual K U →ₗ[K] W)
    (h : IsDiagonalDualPairing evA evB sd) (f : Module.Dual K U) :
    diagonalPairingLinearEquiv sd h f = sd f :=
  rfl

/-- The underlying linear map of `PaperLib.Module.Dual.diagonalPairingLinearEquiv` is `sd`. -/
@[simp, grind =]
theorem diagonalPairingLinearEquiv_toLinearMap (sd : Module.Dual K U →ₗ[K] W)
    (h : IsDiagonalDualPairing evA evB sd) :
    (diagonalPairingLinearEquiv sd h).toLinearMap = sd := by
  ext
  rfl

/-- Applying the inverse of `PaperLib.Module.Dual.diagonalPairingLinearEquiv` to `sd f` recovers
`f`. -/
@[simp, grind =]
theorem diagonalPairingLinearEquiv_symm_apply_apply (sd : Module.Dual K U →ₗ[K] W)
    (h : IsDiagonalDualPairing evA evB sd) (f : Module.Dual K U) :
    (diagonalPairingLinearEquiv sd h).symm (sd f) = f :=
  (diagonalPairingLinearEquiv sd h).symm_apply_apply f

/-- Applying `sd` after the inverse of `PaperLib.Module.Dual.diagonalPairingLinearEquiv` recovers
`w`. -/
@[simp, grind =]
theorem apply_diagonalPairingLinearEquiv_symm_apply (sd : Module.Dual K U →ₗ[K] W)
    (h : IsDiagonalDualPairing evA evB sd) (w : W) :
    sd ((diagonalPairingLinearEquiv sd h).symm w) = w :=
  (diagonalPairingLinearEquiv sd h).apply_symm_apply w

end PairingProperties

end DiagonalPairing

section RatProdWitnesses

private def ratProdProj (i : Fin 2) : Module.Dual ℚ (ℚ × ℚ) :=
  if i = 0 then LinearMap.fst ℚ ℚ ℚ else LinearMap.snd ℚ ℚ ℚ

@[simp]
private theorem ratProdProj_zero : ratProdProj 0 = LinearMap.fst ℚ ℚ ℚ :=
  rfl

@[simp]
private theorem ratProdProj_one : ratProdProj 1 = LinearMap.snd ℚ ℚ ℚ :=
  rfl

private def ratProdDualEval : Module.Dual ℚ (ℚ × ℚ) →ₗ[ℚ] ℚ × ℚ where
  toFun f := (f (1, 0), f (0, 1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
private theorem ratProdDualEval_apply (f : Module.Dual ℚ (ℚ × ℚ)) :
    ratProdDualEval f = (f (1, 0), f (0, 1)) :=
  rfl

private theorem isDiagonalDualPairing_ratProd :
    IsDiagonalDualPairing ratProdProj ratProdProj ratProdDualEval where
  finiteDimensional_left := inferInstance
  finiteDimensional_right := inferInstance
  finrank_left := by simp [Module.finrank_prod]
  finrank_right := by simp [Module.finrank_prod]
  eval_ne_zero_iff i j := by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => simp
    | ⟨0, _⟩, ⟨1, _⟩ => simp
    | ⟨1, _⟩, ⟨0, _⟩ => simp
    | ⟨1, _⟩, ⟨1, _⟩ => simp

private theorem not_isDiagonalDualPairing_ratProd_const :
    ¬ IsDiagonalDualPairing ratProdProj (fun _ : Fin 2 ↦ LinearMap.fst ℚ ℚ ℚ) ratProdDualEval :=
  fun h ↦ h.eval_diag_ne_zero 1 (by simp)

-- Non-vacuity and non-tautology sanity checks on `ℚ × ℚ` indexed by `Fin 2`.
example :
    ∃ (evA evB : Fin 2 → Module.Dual ℚ (ℚ × ℚ)) (sd : Module.Dual ℚ (ℚ × ℚ) →ₗ[ℚ] ℚ × ℚ),
      IsDiagonalDualPairing evA evB sd :=
  ⟨ratProdProj, ratProdProj, ratProdDualEval, isDiagonalDualPairing_ratProd⟩

example :
    ∃ (evA evB : Fin 2 → Module.Dual ℚ (ℚ × ℚ)) (sd : Module.Dual ℚ (ℚ × ℚ) →ₗ[ℚ] ℚ × ℚ),
      ¬ IsDiagonalDualPairing evA evB sd :=
  ⟨ratProdProj, fun _ ↦ LinearMap.fst ℚ ℚ ℚ, ratProdDualEval,
    not_isDiagonalDualPairing_ratProd_const⟩

end RatProdWitnesses

section CompositeQuotCriterion

variable {K ι V U W : Type*} [Field K] [Fintype ι]
  [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
  [FiniteDimensional K V] [FiniteDimensional K U] [FiniteDimensional K W]

/-- Given an injective family `S : ι → Submodule K V` of `l`-dimensional subspaces of a
finite-dimensional `K`-vector space `V`, if nonvanishing of `PaperLib.Submodule.compositeQuotMap`
forces `Δ i j = 0` while `Δ i i ≠ 0` and `θ i j ≠ 0`, then any `K`-linear map
`sd : Module.Dual K U →ₗ[K] W` between `Fintype.card ι`-dimensional spaces satisfying
`evB j (sd (evA i)) = Δ i j * θ i j` forms a diagonal dual pairing indexed by `ι`. -/
theorem isDiagonalDualPairing_of_compositeQuotMap {l : ℕ} {S : ι → _root_.Submodule K V}
    (hinj : Function.Injective S) (hdim : ∀ i : ι, Module.finrank K ↥(S i) = l)
    (hU : Module.finrank K U = Fintype.card ι) (hW : Module.finrank K W = Fintype.card ι)
    (evA : ι → Module.Dual K U) (evB : ι → Module.Dual K W)
    (sd : Module.Dual K U →ₗ[K] W) (Δ θ : ι → ι → K)
    (hentry : ∀ i j, evB j (sd (evA i)) = Δ i j * θ i j)
    (hΔvanish : ∀ i j, Submodule.compositeQuotMap (S i) (S j) ≠ 0 → Δ i j = 0)
    (hΔdiag : ∀ i, Δ i i ≠ 0) (hθ : ∀ i j, θ i j ≠ 0) :
    IsDiagonalDualPairing evA evB sd :=
  isDiagonalDualPairing_of_factored_eval evA evB sd hU hW Δ θ hentry
    (fun i j ↦ ⟨fun hne ↦ by_contra fun hij ↦
      hne (hΔvanish i j (Submodule.compositeQuotMap_ne_zero_of_ne hinj hdim hij)),
      fun hij ↦ hij ▸ hΔdiag i⟩) hθ

end CompositeQuotCriterion

/-! ### Section 4: Intertwined and Restricted Dual Linear Equivalences -/

section IntertwinedDiagonal

variable {K ι U W U₀ W₀ : Type*} [Field K] [Fintype ι]
  [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
  [AddCommGroup U₀] [Module K U₀] [AddCommGroup W₀] [Module K W₀]

/-- Bijectivity of a dual-to-primal `K`-linear map `ψ : Module.Dual K U →ₗ[K] W` intertwined via
`(ΦU, ΦW)` with a diagonal dual pairing indexed by `ι` on `(U₀, W₀)`. -/
theorem bijective_of_intertwined_diagonal
    (ΦU : Module.Dual K U ≃ₗ[K] Module.Dual K U₀) (ΦW : W ≃ₗ[K] W₀)
    (ψ : Module.Dual K U →ₗ[K] W) (ψ₀ : Module.Dual K U₀ →ₗ[K] W₀)
    (hcomm : ∀ f, ψ₀ (ΦU f) = ΦW (ψ f))
    {evA : ι → Module.Dual K U₀} {evB : ι → Module.Dual K W₀}
    (hdiag : IsDiagonalDualPairing evA evB ψ₀) :
    Function.Bijective ψ :=
  (bijective_of_intertwined_iff ΦU ΦW ψ ψ₀ hcomm).mpr (bijective_of_isDiagonalDualPairing hdiag)

/-- Finite-dimensionality of `U` over `K` transferred along a `K`-linear equivalence
`ΦU₀ : U ≃ₗ[K] U₀` from a diagonal dual pairing on `(U₀, W₀)`. -/
theorem finiteDimensional_left_of_intertwined_diagonal (ΦU₀ : U ≃ₗ[K] U₀)
    {evA : ι → Module.Dual K U₀} {evB : ι → Module.Dual K W₀} {ψ₀ : Module.Dual K U₀ →ₗ[K] W₀}
    (hdiag : IsDiagonalDualPairing evA evB ψ₀) :
    FiniteDimensional K U := by
  have := hdiag.finiteDimensional_left
  exact Module.Finite.equiv ΦU₀.symm

/-- Finite-dimensionality of `W` over `K` transferred along a `K`-linear equivalence
`ΦW : W ≃ₗ[K] W₀` from a diagonal dual pairing on `(U₀, W₀)`. -/
theorem finiteDimensional_right_of_intertwined_diagonal (ΦW : W ≃ₗ[K] W₀)
    {evA : ι → Module.Dual K U₀} {evB : ι → Module.Dual K W₀} {ψ₀ : Module.Dual K U₀ →ₗ[K] W₀}
    (hdiag : IsDiagonalDualPairing evA evB ψ₀) :
    FiniteDimensional K W := by
  have := hdiag.finiteDimensional_right
  exact Module.Finite.equiv ΦW.symm

/-- Dimension identity `Module.finrank K U = Fintype.card ι` transferred along a `K`-linear
equivalence `ΦU₀ : U ≃ₗ[K] U₀` from a diagonal dual pairing indexed by `ι` on `(U₀, W₀)`. -/
theorem finrank_left_of_intertwined_diagonal (ΦU₀ : U ≃ₗ[K] U₀)
    {evA : ι → Module.Dual K U₀} {evB : ι → Module.Dual K W₀} {ψ₀ : Module.Dual K U₀ →ₗ[K] W₀}
    (hdiag : IsDiagonalDualPairing evA evB ψ₀) :
    Module.finrank K U = Fintype.card ι :=
  ΦU₀.finrank_eq.trans hdiag.finrank_left

/-- Dimension identity `Module.finrank K W = Fintype.card ι` transferred along a `K`-linear
equivalence `ΦW : W ≃ₗ[K] W₀` from a diagonal dual pairing indexed by `ι` on `(U₀, W₀)`. -/
theorem finrank_right_of_intertwined_diagonal (ΦW : W ≃ₗ[K] W₀)
    {evA : ι → Module.Dual K U₀} {evB : ι → Module.Dual K W₀} {ψ₀ : Module.Dual K U₀ →ₗ[K] W₀}
    (hdiag : IsDiagonalDualPairing evA evB ψ₀) :
    Module.finrank K W = Fintype.card ι :=
  ΦW.finrank_eq.trans hdiag.finrank_right

/-- Equality of dimensions `Module.finrank K U = Module.finrank K W` transferred along `K`-linear
equivalences `ΦU₀ : U ≃ₗ[K] U₀` and `ΦW : W ≃ₗ[K] W₀` from a diagonal dual pairing on
`(U₀, W₀)`. -/
theorem finrank_eq_of_intertwined_diagonal (ΦU₀ : U ≃ₗ[K] U₀) (ΦW : W ≃ₗ[K] W₀)
    {evA : ι → Module.Dual K U₀} {evB : ι → Module.Dual K W₀} {ψ₀ : Module.Dual K U₀ →ₗ[K] W₀}
    (hdiag : IsDiagonalDualPairing evA evB ψ₀) :
    Module.finrank K U = Module.finrank K W :=
  (finrank_left_of_intertwined_diagonal ΦU₀ hdiag).trans
    (finrank_right_of_intertwined_diagonal ΦW hdiag).symm

/-- Bundled `K`-linear equivalence `Module.Dual K U ≃ₗ[K] W` obtained by intertwining
`ψ : Module.Dual K U →ₗ[K] W` with a diagonal dual pairing indexed by `ι` on `(U₀, W₀)`. -/
@[expose] noncomputable def intertwinedLinearEquiv
    (ΦU : Module.Dual K U ≃ₗ[K] Module.Dual K U₀) (ΦW : W ≃ₗ[K] W₀)
    (ψ : Module.Dual K U →ₗ[K] W) (ψ₀ : Module.Dual K U₀ →ₗ[K] W₀)
    (hcomm : ∀ f, ψ₀ (ΦU f) = ΦW (ψ f))
    {evA : ι → Module.Dual K U₀} {evB : ι → Module.Dual K W₀}
    (hdiag : IsDiagonalDualPairing evA evB ψ₀) :
    Module.Dual K U ≃ₗ[K] W :=
  LinearEquiv.ofBijective ψ (bijective_of_intertwined_diagonal ΦU ΦW ψ ψ₀ hcomm hdiag)

/-- Evaluating `PaperLib.Module.Dual.intertwinedLinearEquiv` at `f : Module.Dual K U` yields
`ψ f`. -/
@[simp, grind =]
theorem intertwinedLinearEquiv_apply
    (ΦU : Module.Dual K U ≃ₗ[K] Module.Dual K U₀) (ΦW : W ≃ₗ[K] W₀)
    (ψ : Module.Dual K U →ₗ[K] W) (ψ₀ : Module.Dual K U₀ →ₗ[K] W₀)
    (hcomm : ∀ f, ψ₀ (ΦU f) = ΦW (ψ f))
    {evA : ι → Module.Dual K U₀} {evB : ι → Module.Dual K W₀}
    (hdiag : IsDiagonalDualPairing evA evB ψ₀) (f : Module.Dual K U) :
    intertwinedLinearEquiv ΦU ΦW ψ ψ₀ hcomm hdiag f = ψ f :=
  rfl

/-- The underlying linear map of `PaperLib.Module.Dual.intertwinedLinearEquiv` is `ψ`. -/
@[simp, grind =]
theorem intertwinedLinearEquiv_toLinearMap
    (ΦU : Module.Dual K U ≃ₗ[K] Module.Dual K U₀) (ΦW : W ≃ₗ[K] W₀)
    (ψ : Module.Dual K U →ₗ[K] W) (ψ₀ : Module.Dual K U₀ →ₗ[K] W₀)
    (hcomm : ∀ f, ψ₀ (ΦU f) = ΦW (ψ f))
    {evA : ι → Module.Dual K U₀} {evB : ι → Module.Dual K W₀}
    (hdiag : IsDiagonalDualPairing evA evB ψ₀) :
    (intertwinedLinearEquiv ΦU ΦW ψ ψ₀ hcomm hdiag).toLinearMap = ψ := by
  ext
  rfl

/-- Applying the inverse of `PaperLib.Module.Dual.intertwinedLinearEquiv` to `ψ f` recovers `f`. -/
@[simp, grind =]
theorem intertwinedLinearEquiv_symm_apply_apply
    (ΦU : Module.Dual K U ≃ₗ[K] Module.Dual K U₀) (ΦW : W ≃ₗ[K] W₀)
    (ψ : Module.Dual K U →ₗ[K] W) (ψ₀ : Module.Dual K U₀ →ₗ[K] W₀)
    (hcomm : ∀ f, ψ₀ (ΦU f) = ΦW (ψ f))
    {evA : ι → Module.Dual K U₀} {evB : ι → Module.Dual K W₀}
    (hdiag : IsDiagonalDualPairing evA evB ψ₀) (f : Module.Dual K U) :
    (intertwinedLinearEquiv ΦU ΦW ψ ψ₀ hcomm hdiag).symm (ψ f) = f :=
  (intertwinedLinearEquiv ΦU ΦW ψ ψ₀ hcomm hdiag).symm_apply_apply f

/-- Applying `ψ` after the inverse of `PaperLib.Module.Dual.intertwinedLinearEquiv` recovers
`w`. -/
@[simp, grind =]
theorem apply_intertwinedLinearEquiv_symm_apply
    (ΦU : Module.Dual K U ≃ₗ[K] Module.Dual K U₀) (ΦW : W ≃ₗ[K] W₀)
    (ψ : Module.Dual K U →ₗ[K] W) (ψ₀ : Module.Dual K U₀ →ₗ[K] W₀)
    (hcomm : ∀ f, ψ₀ (ΦU f) = ΦW (ψ f))
    {evA : ι → Module.Dual K U₀} {evB : ι → Module.Dual K W₀}
    (hdiag : IsDiagonalDualPairing evA evB ψ₀) (w : W) :
    ψ ((intertwinedLinearEquiv ΦU ΦW ψ ψ₀ hcomm hdiag).symm w) = w :=
  (intertwinedLinearEquiv ΦU ΦW ψ ψ₀ hcomm hdiag).apply_symm_apply w

end IntertwinedDiagonal

section RestrictedIntertwined

variable {K U W U₁ W₁ : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
  [AddCommGroup U₁] [Module K U₁] [AddCommGroup W₁] [Module K W₁]
  [FiniteDimensional K U₁] [FiniteDimensional K W₁]

/-- When `U₁` and `W₁` are finite-dimensional over `K` with
`Module.finrank K (Module.Dual K U₁) = Module.finrank K W₁`, an injective `K`-linear map
`ρ : Module.Dual K U₁ →ₗ[K] Module.Dual K U` intertwining `ψ₁ : Module.Dual K U₁ →ₗ[K] W₁` with a
bijective map `ψ : Module.Dual K U →ₗ[K] W` via `ψ (ρ f) = μ (ψ₁ f)` forces `ψ₁` to be
bijective. -/
theorem bijective_of_injective_intertwined
    (ψ₁ : Module.Dual K U₁ →ₗ[K] W₁) (ψ : Module.Dual K U →ₗ[K] W)
    (ρ : Module.Dual K U₁ →ₗ[K] Module.Dual K U) (μ : W₁ →ₗ[K] W)
    (hcomm : ∀ f, ψ (ρ f) = μ (ψ₁ f)) (hρ : Function.Injective ρ)
    (hψ : Function.Bijective ψ)
    (hdim : Module.finrank K (Module.Dual K U₁) = Module.finrank K W₁) :
    Function.Bijective ψ₁ := by
  have hinj : Function.Injective ψ₁ := fun f₁ f₂ hf ↦
    hρ (hψ.injective (by rw [hcomm f₁, hcomm f₂, hf]))
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

/-- Bijectivity of `ψ₁ : Module.Dual K U₁ →ₗ[K] W₁` deduced from an injective map
`ρ : Module.Dual K U₁ →ₗ[K] Module.Dual K U` into an ambient map `ψ : Module.Dual K U →ₗ[K] W`
intertwined via `(ΦU, ΦW)` with a diagonal dual pairing indexed by `ι` on `(U₀, W₀)`. -/
theorem bijective_of_injective_intertwined_diagonal {ι U₀ W₀ : Type*} [Fintype ι]
    [AddCommGroup U₀] [Module K U₀] [AddCommGroup W₀] [Module K W₀]
    (ΦU : Module.Dual K U ≃ₗ[K] Module.Dual K U₀) (ΦW : W ≃ₗ[K] W₀)
    (ψ₁ : Module.Dual K U₁ →ₗ[K] W₁) (ψ : Module.Dual K U →ₗ[K] W)
    (ψ₀ : Module.Dual K U₀ →ₗ[K] W₀)
    (hcomm₀ : ∀ f, ψ₀ (ΦU f) = ΦW (ψ f))
    {evA : ι → Module.Dual K U₀} {evB : ι → Module.Dual K W₀}
    (hdiag : IsDiagonalDualPairing evA evB ψ₀)
    (ρ : Module.Dual K U₁ →ₗ[K] Module.Dual K U) (μ : W₁ →ₗ[K] W)
    (hcomm : ∀ f, ψ (ρ f) = μ (ψ₁ f)) (hρ : Function.Injective ρ)
    (hdim : Module.finrank K (Module.Dual K U₁) = Module.finrank K W₁) :
    Function.Bijective ψ₁ :=
  bijective_of_injective_intertwined ψ₁ ψ ρ μ hcomm hρ
    (bijective_of_intertwined_diagonal ΦU ΦW ψ ψ₀ hcomm₀ hdiag) hdim

/-- Bundled `K`-linear equivalence `Module.Dual K U₁ ≃ₗ[K] W₁` induced by
`PaperLib.Module.Dual.bijective_of_injective_intertwined`. -/
@[expose] noncomputable def restrictedLinearEquiv
    (ψ₁ : Module.Dual K U₁ →ₗ[K] W₁) (ψ : Module.Dual K U →ₗ[K] W)
    (ρ : Module.Dual K U₁ →ₗ[K] Module.Dual K U) (μ : W₁ →ₗ[K] W)
    (hcomm : ∀ f, ψ (ρ f) = μ (ψ₁ f)) (hρ : Function.Injective ρ)
    (hψ : Function.Bijective ψ)
    (hdim : Module.finrank K (Module.Dual K U₁) = Module.finrank K W₁) :
    Module.Dual K U₁ ≃ₗ[K] W₁ :=
  LinearEquiv.ofBijective ψ₁ (bijective_of_injective_intertwined ψ₁ ψ ρ μ hcomm hρ hψ hdim)

/-- Evaluating `PaperLib.Module.Dual.restrictedLinearEquiv` at `f : Module.Dual K U₁` yields
`ψ₁ f`. -/
@[simp, grind =]
theorem restrictedLinearEquiv_apply
    (ψ₁ : Module.Dual K U₁ →ₗ[K] W₁) (ψ : Module.Dual K U →ₗ[K] W)
    (ρ : Module.Dual K U₁ →ₗ[K] Module.Dual K U) (μ : W₁ →ₗ[K] W)
    (hcomm : ∀ f, ψ (ρ f) = μ (ψ₁ f)) (hρ : Function.Injective ρ)
    (hψ : Function.Bijective ψ)
    (hdim : Module.finrank K (Module.Dual K U₁) = Module.finrank K W₁)
    (f : Module.Dual K U₁) :
    restrictedLinearEquiv ψ₁ ψ ρ μ hcomm hρ hψ hdim f = ψ₁ f :=
  rfl

/-- The underlying linear map of `PaperLib.Module.Dual.restrictedLinearEquiv` is `ψ₁`. -/
@[simp, grind =]
theorem restrictedLinearEquiv_toLinearMap
    (ψ₁ : Module.Dual K U₁ →ₗ[K] W₁) (ψ : Module.Dual K U →ₗ[K] W)
    (ρ : Module.Dual K U₁ →ₗ[K] Module.Dual K U) (μ : W₁ →ₗ[K] W)
    (hcomm : ∀ f, ψ (ρ f) = μ (ψ₁ f)) (hρ : Function.Injective ρ)
    (hψ : Function.Bijective ψ)
    (hdim : Module.finrank K (Module.Dual K U₁) = Module.finrank K W₁) :
    (restrictedLinearEquiv ψ₁ ψ ρ μ hcomm hρ hψ hdim).toLinearMap = ψ₁ := by
  ext
  rfl

/-- Applying the inverse of `PaperLib.Module.Dual.restrictedLinearEquiv` to `ψ₁ f` recovers
`f`. -/
@[simp, grind =]
theorem restrictedLinearEquiv_symm_apply_apply
    (ψ₁ : Module.Dual K U₁ →ₗ[K] W₁) (ψ : Module.Dual K U →ₗ[K] W)
    (ρ : Module.Dual K U₁ →ₗ[K] Module.Dual K U) (μ : W₁ →ₗ[K] W)
    (hcomm : ∀ f, ψ (ρ f) = μ (ψ₁ f)) (hρ : Function.Injective ρ)
    (hψ : Function.Bijective ψ)
    (hdim : Module.finrank K (Module.Dual K U₁) = Module.finrank K W₁)
    (f : Module.Dual K U₁) :
    (restrictedLinearEquiv ψ₁ ψ ρ μ hcomm hρ hψ hdim).symm (ψ₁ f) = f :=
  (restrictedLinearEquiv ψ₁ ψ ρ μ hcomm hρ hψ hdim).symm_apply_apply f

/-- Applying `ψ₁` after the inverse of `PaperLib.Module.Dual.restrictedLinearEquiv` recovers
`w`. -/
@[simp, grind =]
theorem apply_restrictedLinearEquiv_symm_apply
    (ψ₁ : Module.Dual K U₁ →ₗ[K] W₁) (ψ : Module.Dual K U →ₗ[K] W)
    (ρ : Module.Dual K U₁ →ₗ[K] Module.Dual K U) (μ : W₁ →ₗ[K] W)
    (hcomm : ∀ f, ψ (ρ f) = μ (ψ₁ f)) (hρ : Function.Injective ρ)
    (hψ : Function.Bijective ψ)
    (hdim : Module.finrank K (Module.Dual K U₁) = Module.finrank K W₁)
    (w : W₁) :
    ψ₁ ((restrictedLinearEquiv ψ₁ ψ ρ μ hcomm hρ hψ hdim).symm w) = w :=
  (restrictedLinearEquiv ψ₁ ψ ρ μ hcomm hρ hψ hdim).apply_symm_apply w

end RestrictedIntertwined

end Module.Dual

end PaperLib
