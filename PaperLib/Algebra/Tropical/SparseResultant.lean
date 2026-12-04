/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Normed.Ring.Basic

import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Sparse Mixed Resultant Elimination and Height-Specialization Finiteness

This module establishes the sparse mixed resultant elimination theorem for systems of $d + 1$
Laurent polynomials in $d$ torus variables with prescribed finite monomial supports
$(A_i)_{i \in \kappa}$ ($\lvert \kappa \rvert \ge \lvert \iota \rvert + 1$), together with
nonvanishing under support-injective monomial weight specializations, proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Universal Mixed Laurent System and Localization Elimination**:
   Given finite variable indices `ι` ($d = \lvert \iota \rvert$), equation indices `κ`
   ($\lvert \kappa \rvert \ge d + 1$), and nonempty finite supports `A : κ → Finset (ι → ℤ)`,
   picking a reference exponent `a₀ i ∈ A i` for each `i : κ` defines an elimination map from the
   universal coefficient ring `MvPolynomial (Σ i, A i) ℤ` into the localized Laurent algebra
   `Localization.Away (∏ j : ι, X (Sum.inr j))` over
   `MvPolynomial ((Σ i, {a : A i // a ≠ a₀ i}) ⊕ ι) ℤ` that annihilates every universal equation
   $\sum_{a \in A_i} \gamma_{i,a} x^a = 0$.
2. **Existence of Nonzero Integer Sparse Eliminants
   (`PaperLib.MvPolynomial.exists_nonzero_sparseEliminant`)**:
   Comparing transcendence degrees over `ℚ` between the `∑ i, (A i).card` universal
   coefficients and the `(∑ i, (A i).card) - \lvert \kappa \rvert + d` localization generators
   shows that the elimination map has nontrivial kernel, yielding a nonzero integer polynomial
   `R : MvPolynomial (Σ i, A i) ℤ` such that
   `MvPolynomial.eval₂ (Int.castRingHom K) γ R = 0` for every commutative ring `K` and every
   coefficient tuple `γ : (Σ i, A i) → K` for which the specialized mixed Laurent system admits
   a common zero `u : ι → Kˣ` in the algebraic torus.
3. **Height Specialization and Open-Cone Monomial Separation**:
   Specializing coefficients along a weight function `ω : V → ℕ` via
   `γ v ↦ C (κ v) * X ^ ω v` (`PaperLib.MvPolynomial.heightSpecPoly`) preserves nonvanishing
   whenever `ω` induces an injective linear pairing `u ↦ ∑ v ∈ u.support, u v * ω v` on
   `R.support` over an integral domain of characteristic zero
   (`PaperLib.MvPolynomial.heightSpecPoly_ne_zero_of_injOn`), implying that only finitely many
   parameters `t : K` admit torus solutions
   (`PaperLib.MvPolynomial.finite_torusSoluble_heightSpec`).
   Moreover, any nonempty open set `U ⊆ (V → ℝ)` invariant under positive scaling and shifts by
   the all-ones vector contains an integer height vector `ω : V → ℕ` whose pairing separates any
   finite family of finite supports (`PaperLib.MvPolynomial.exists_nat_mem_openCone_injOn`).

## Main definitions

* `PaperLib.MvPolynomial.torusMonomialEval`: evaluation of an integer Laurent exponent vector at a
  torus unit tuple.
* `PaperLib.MvPolynomial.MixedLaurentSoluble`: existence of a common torus zero for a mixed Laurent
  system.
* `PaperLib.MvPolynomial.weightPairing`: linear pairing between a monomial exponent vector and a
  weight function.
* `PaperLib.MvPolynomial.heightSpecPoly`: univariate height specialization of an integer
  multivariate polynomial.

## Main results

* `PaperLib.MvPolynomial.exists_nonzero_sparseEliminant`: existence of a nonzero universal integer
  sparse eliminant for any overdetermined mixed Laurent support family.
* `PaperLib.MvPolynomial.eval_heightSpecPoly`,
  `PaperLib.MvPolynomial.heightSpecPoly_ne_zero_of_injOn`: evaluation and nonvanishing of
  support-injective height specializations.
* `PaperLib.MvPolynomial.finite_torusSoluble_heightSpec`: finiteness of torus-soluble parameter
  values along a support-injective height specialization.
* `PaperLib.MvPolynomial.exists_nat_mem_openCone_injOn`: existence of a separating nonnegative
  integer height vector inside any nonempty scaling- and shift-invariant open cone.

## References

* I. M. Gelfand, M. M. Kapranov, and A. V. Zelevinsky, *Discriminants, Resultants, and
  Multidimensional Determinants*, Birkhäuser, Boston, 1994, `doi:10.1007/978-0-8176-4771-1`.
* D. Maclagan and B. Sturmfels, *Introduction to Tropical Geometry*, Graduate Studies in
  Mathematics 161, American Mathematical Society, 2015, `ISBN 978-0-8218-5198-2`,
  `doi:10.1090/gsm/161`.
-/

public section

open scoped BigOperators
open MvPolynomial

namespace PaperLib.MvPolynomial

/-! ### Mixed Laurent systems and sparse resultant elimination -/

section SparseElimination

variable {ι κ K : Type*} [Fintype ι] [CommRing K]

/-- Evaluates a Laurent monomial `a : ι → ℤ` at a torus unit tuple `u : ι → Kˣ` as
`∏ j : ι, ((u j ^ a j : Kˣ) : K)`. -/
@[expose] def torusMonomialEval (a : ι → ℤ) (u : ι → Kˣ) : K :=
  ∏ j : ι, ((u j ^ a j : Kˣ) : K)

/-- Definitional unfolding of `PaperLib.MvPolynomial.torusMonomialEval`. -/
theorem torusMonomialEval_def (a : ι → ℤ) (u : ι → Kˣ) :
    torusMonomialEval a u = ∏ j : ι, ((u j ^ a j : Kˣ) : K) := rfl

/-- Torus monomial evaluation at the zero exponent vector equals `1`. -/
@[simp]
theorem torusMonomialEval_zero (u : ι → Kˣ) :
    torusMonomialEval (0 : ι → ℤ) u = 1 := by
  simp [torusMonomialEval]

/-- Torus monomial evaluation is multiplicative with respect to addition of exponent vectors. -/
theorem torusMonomialEval_add (a b : ι → ℤ) (u : ι → Kˣ) :
    torusMonomialEval (a + b) u = torusMonomialEval a u * torusMonomialEval b u := by
  simp only [torusMonomialEval, ← Finset.prod_mul_distrib, Pi.add_apply]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← Units.val_mul, zpow_add]

/-- Every torus monomial evaluation at a unit tuple is a unit. -/
theorem isUnit_torusMonomialEval (a : ι → ℤ) (u : ι → Kˣ) :
    IsUnit (torusMonomialEval a u) := by
  unfold torusMonomialEval
  rw [IsUnit.prod_iff]
  intro j _
  exact (u j ^ a j).isUnit

/-- Torus monomial evaluation splits across differences of integer exponent vectors. -/
theorem torusMonomialEval_sub_mul (a b : ι → ℤ) (u : ι → Kˣ) :
    torusMonomialEval (a - b) u * torusMonomialEval b u = torusMonomialEval a u := by
  rw [← torusMonomialEval_add, sub_add_cancel]

/-- A coefficient tuple `γ : (Σ i, A i) → K` is *torus-soluble* for the mixed support family
`A : κ → Finset (ι → ℤ)` if there exists `u : ι → Kˣ` such that
`∑ a : A i, γ ⟨i, a⟩ * torusMonomialEval a.1 u = 0` for every `i : κ`. -/
@[expose] def MixedLaurentSoluble (A : κ → Finset (ι → ℤ)) (γ : (Σ i, A i) → K) : Prop :=
  ∃ u : ι → Kˣ, ∀ i : κ, ∑ a : A i, γ ⟨i, a⟩ * torusMonomialEval a.1 u = 0

/-- Definitional unfolding of `PaperLib.MvPolynomial.MixedLaurentSoluble`. -/
theorem mixedLaurentSoluble_def (A : κ → Finset (ι → ℤ)) (γ : (Σ i, A i) → K) :
    MixedLaurentSoluble A γ ↔
      ∃ u : ι → Kˣ, ∀ i : κ, ∑ a : A i, γ ⟨i, a⟩ * torusMonomialEval a.1 u = 0 :=
  Iff.rfl

section EliminationConstruction

private abbrev ElimVar (A : κ → Finset (ι → ℤ)) (a₀ : ∀ i : κ, A i) : Type _ :=
  (Σ i : κ, {a : A i // a ≠ a₀ i}) ⊕ ι

private noncomputable def elimTorusProd (A : κ → Finset (ι → ℤ)) (a₀ : ∀ i : κ, A i) :
    MvPolynomial (ElimVar A a₀) ℤ :=
  ∏ j : ι, X (Sum.inr j)

private theorem elimTorusProd_ne_zero (A : κ → Finset (ι → ℤ)) (a₀ : ∀ i : κ, A i) :
    elimTorusProd A a₀ ≠ 0 := by
  unfold elimTorusProd
  rw [Finset.prod_ne_zero_iff]
  intro j _
  exact X_ne_zero _

private theorem elimLocRing_isUnit_X (A : κ → Finset (ι → ℤ)) (a₀ : ∀ i : κ, A i) (j : ι) :
    IsUnit (algebraMap (MvPolynomial (ElimVar A a₀) ℤ)
      (Localization.Away (elimTorusProd A a₀)) (X (Sum.inr j))) := by
  have hprod : IsUnit (algebraMap (MvPolynomial (ElimVar A a₀) ℤ)
      (Localization.Away (elimTorusProd A a₀)) (elimTorusProd A a₀)) :=
    IsLocalization.Away.algebraMap_isUnit (elimTorusProd A a₀)
  unfold elimTorusProd at hprod
  rw [map_prod, IsUnit.prod_iff] at hprod
  exact hprod j (Finset.mem_univ j)

private noncomputable def elimTorusUnit (A : κ → Finset (ι → ℤ)) (a₀ : ∀ i : κ, A i) (j : ι) :
    (Localization.Away (elimTorusProd A a₀))ˣ :=
  (elimLocRing_isUnit_X A a₀ j).unit

private noncomputable def elimCoeff
    (A : κ → Finset (ι → ℤ)) (a₀ : ∀ i : κ, A i) (v : Σ i : κ, A i) :
    Localization.Away (elimTorusProd A a₀) :=
  by
    classical
    exact if h : v.2 = a₀ v.1 then
      -∑ a : {a : A v.1 // a ≠ a₀ v.1},
        algebraMap (MvPolynomial (ElimVar A a₀) ℤ)
          (Localization.Away (elimTorusProd A a₀)) (X (Sum.inl ⟨v.1, a⟩)) *
          torusMonomialEval (a.1.1 - (a₀ v.1).1) (elimTorusUnit A a₀)
    else
      algebraMap (MvPolynomial (ElimVar A a₀) ℤ)
        (Localization.Away (elimTorusProd A a₀)) (X (Sum.inl ⟨v.1, ⟨v.2, h⟩⟩))

private noncomputable def elimRatEmb (A : κ → Finset (ι → ℤ)) (a₀ : ∀ i : κ, A i) :
    MvPolynomial (ElimVar A a₀) ℤ →+* FractionRing (MvPolynomial (ElimVar A a₀) ℚ) :=
  (algebraMap (MvPolynomial (ElimVar A a₀) ℚ)
    (FractionRing (MvPolynomial (ElimVar A a₀) ℚ))).comp
    (MvPolynomial.map (Int.castRingHom ℚ))

omit [Fintype ι] in
private theorem injective_elimRatEmb (A : κ → Finset (ι → ℤ)) (a₀ : ∀ i : κ, A i) :
    Function.Injective (elimRatEmb A a₀) :=
  (IsFractionRing.injective (MvPolynomial (ElimVar A a₀) ℚ)
    (FractionRing (MvPolynomial (ElimVar A a₀) ℚ))).comp
    (MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective)

private noncomputable def locToRatFunc
    (A : κ → Finset (ι → ℤ)) (a₀ : ∀ i : κ, A i) :
    Localization.Away (elimTorusProd A a₀) →+*
      FractionRing (MvPolynomial (ElimVar A a₀) ℚ) :=
  IsLocalization.Away.lift (elimTorusProd A a₀)
    (IsUnit.mk0 (elimRatEmb A a₀ (elimTorusProd A a₀))
      (map_ne_zero_of_mem_nonZeroDivisors (elimRatEmb A a₀) (injective_elimRatEmb A a₀)
        (mem_nonZeroDivisors_of_ne_zero (elimTorusProd_ne_zero A a₀))))

private theorem injective_locToRatFunc
    (A : κ → Finset (ι → ℤ)) (a₀ : ∀ i : κ, A i) :
    Function.Injective (locToRatFunc A a₀) := by
  rw [RingHom.injective_iff_ker_eq_bot, Submodule.eq_bot_iff]
  intro z hz
  rw [RingHom.mem_ker] at hz
  obtain ⟨⟨r, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers (elimTorusProd A a₀)) z
  have h0 : locToRatFunc A a₀ (z * algebraMap _ _ s.1) = 0 := by
    rw [map_mul, hz, zero_mul]
  rw [hs] at h0
  have hr0 : r = 0 := by
    have hmap0 : MvPolynomial.map (Int.castRingHom ℚ) r = 0 := by
      simpa [locToRatFunc, elimRatEmb] using h0
    exact MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using hmap0)
  rw [hr0, map_zero] at hs
  have hs_unit : IsUnit (algebraMap (MvPolynomial (ElimVar A a₀) ℤ)
      (Localization.Away (elimTorusProd A a₀)) s.1) :=
    IsLocalization.map_units (Localization.Away (elimTorusProd A a₀)) s
  exact hs_unit.mul_right_eq_zero.mp (mul_comm _ z ▸ hs)

private theorem trdeg_fractionRing_mvPolynomial_rat (σ : Type*) [Fintype σ] :
    Algebra.trdeg ℚ (FractionRing (MvPolynomial σ ℚ)) = Fintype.card σ := by
  let F := FractionRing (MvPolynomial σ ℚ)
  let x : σ → F := fun s ↦ algebraMap (MvPolynomial σ ℚ) F (X s)
  have hx_ind : AlgebraicIndependent ℚ x := by
    have hcomp :
        x = (IsScalarTower.toAlgHom ℚ (MvPolynomial σ ℚ) F) ∘ (X : σ → MvPolynomial σ ℚ) := rfl
    rw [hcomp]
    exact (AlgHom.algebraicIndependent_iff (IsScalarTower.toAlgHom ℚ (MvPolynomial σ ℚ) F)
      (IsFractionRing.injective (MvPolynomial σ ℚ) F)).mpr
      (MvPolynomial.algebraicIndependent_X σ ℚ)
  have hmem_poly : ∀ r : MvPolynomial σ ℚ,
      algebraMap (MvPolynomial σ ℚ) F r ∈ Algebra.adjoin ℚ (Set.range x) := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C c => exact Subalgebra.algebraMap_mem _ c
    | add p₁ p₂ hp₁ hp₂ =>
      rw [map_add]
      exact Subalgebra.add_mem _ hp₁ hp₂
    | mul_X p₁ s hp₁ =>
      rw [map_mul]
      exact Subalgebra.mul_mem _ hp₁ (Algebra.subset_adjoin (Set.mem_range_self s))
  have htb : IsTranscendenceBasis ℚ x := by
    rw [hx_ind.isTranscendenceBasis_iff_isAlgebraic]
    refine ⟨fun z ↦ ?_⟩
    obtain ⟨⟨p, q⟩, hq⟩ := IsLocalization.surj (nonZeroDivisors (MvPolynomial σ ℚ)) z
    have hq_ne : (⟨algebraMap (MvPolynomial σ ℚ) F q.1, hmem_poly q.1⟩ :
        Algebra.adjoin ℚ (Set.range x)) ≠ 0 := by
      intro h0
      have hq0 : algebraMap (MvPolynomial σ ℚ) F q.1 = 0 := congrArg Subtype.val h0
      exact map_ne_zero_of_mem_nonZeroDivisors (algebraMap (MvPolynomial σ ℚ) F)
        (IsFractionRing.injective (MvPolynomial σ ℚ) F) q.2 hq0
    refine ⟨Polynomial.C ⟨algebraMap (MvPolynomial σ ℚ) F q.1, hmem_poly q.1⟩ * Polynomial.X -
        Polynomial.C ⟨algebraMap (MvPolynomial σ ℚ) F p, hmem_poly p⟩, ?_, ?_⟩
    · intro hpoly0
      have h1 := congrArg (fun f : Polynomial (Algebra.adjoin ℚ (Set.range x)) ↦ f.coeff 1) hpoly0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
        one_ne_zero, ↓reduceIte, sub_zero, Polynomial.coeff_zero] at h1
      exact hq_ne h1
    · simp only [Polynomial.aeval_sub, Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      exact sub_eq_zero.mpr (by simpa [mul_comm] using hq)
  have hcard := htb.cardinalMk_eq_trdeg
  rw [Cardinal.mk_fintype] at hcard
  exact hcard.symm

private theorem not_algebraicIndependent_elimCoeff [Fintype κ]
    (A : κ → Finset (ι → ℤ)) (hcard : Fintype.card ι + 1 ≤ Fintype.card κ)
    (a₀ : ∀ i : κ, A i) :
    ¬ AlgebraicIndependent ℚ
      (fun v : Σ i : κ, A i ↦ locToRatFunc A a₀ (elimCoeff A a₀ v)) := by
  classical
  intro hind
  have hle := hind.lift_cardinalMk_le_trdeg
  rw [trdeg_fractionRing_mvPolynomial_rat (ElimVar A a₀), Cardinal.lift_id, Cardinal.lift_id,
    Cardinal.mk_fintype] at hle
  have hnat : Fintype.card (Σ i : κ, A i) ≤ Fintype.card (ElimVar A a₀) :=
    Nat.cast_le.mp hle
  have hsplit : ∀ i : κ, Fintype.card {a : A i // a ≠ a₀ i} + 1 = Fintype.card (A i) := by
    intro i
    have h1 := Fintype.card_subtype_compl (fun a : A i ↦ a = a₀ i)
    have h2 : Fintype.card {a : A i // a = a₀ i} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨a₀ i, rfl⟩, fun a ↦ Subtype.ext a.2⟩
    have hpos : 0 < Fintype.card (A i) := Fintype.card_pos_iff.mpr ⟨a₀ i⟩
    change Fintype.card {a : A i // ¬ a = a₀ i} + 1 = Fintype.card (A i)
    omega
  have hsum : (∑ i : κ, Fintype.card {a : A i // a ≠ a₀ i}) + Fintype.card κ =
      ∑ i : κ, Fintype.card (A i) := by
    calc (∑ i : κ, Fintype.card {a : A i // a ≠ a₀ i}) + Fintype.card κ
        = ∑ i : κ, (Fintype.card {a : A i // a ≠ a₀ i} + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      _ = ∑ i : κ, Fintype.card (A i) := Finset.sum_congr rfl fun i _ ↦ hsplit i
  simp only [ElimVar, Fintype.card_sigma, Fintype.card_sum] at hnat
  rw [← hsum] at hnat
  omega

private theorem exists_nonzero_int_poly_elimCoeff [Fintype κ]
    (A : κ → Finset (ι → ℤ)) (hcard : Fintype.card ι + 1 ≤ Fintype.card κ)
    (a₀ : ∀ i : κ, A i) :
    ∃ R : MvPolynomial (Σ i : κ, A i) ℤ,
      R ≠ 0 ∧
      MvPolynomial.eval₂ (Int.castRingHom (Localization.Away (elimTorusProd A a₀)))
        (elimCoeff A a₀) R = 0 := by
  classical
  have hnot := not_algebraicIndependent_elimCoeff A hcard a₀
  rw [algebraicIndependent_iff] at hnot
  push Not at hnot
  obtain ⟨P, hP0, hPne⟩ := hnot
  -- Step 1: Clear rational denominators of `P` to build an integer polynomial `R`.
  let D : ℤ := ∏ m ∈ P.support, (P.coeff m).den
  have hDne : D ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m _ ↦ Int.natCast_ne_zero.mpr (P.coeff m).den_nz
  let R : MvPolynomial (Σ i : κ, A i) ℤ :=
    ∑ m ∈ P.support,
      monomial m ((∏ n ∈ P.support.erase m, ((P.coeff n).den : ℤ)) * (P.coeff m).num)
  have hRmap : R.map (Int.castRingHom ℚ) = C (D : ℚ) * P := by
    ext m
    simp only [R, map_sum, map_monomial, coeff_sum, coeff_monomial, coeff_C_mul]
    by_cases hm : m ∈ P.support
    · rw [Finset.sum_eq_single m]
      · simp only [↓reduceIte, D, eq_intCast, Int.cast_mul, Int.cast_prod, Int.cast_natCast]
        rw [← Finset.mul_prod_erase P.support _ hm]
        have hmul : ((P.coeff m).num : ℚ) = (P.coeff m) * ((P.coeff m).den : ℚ) :=
          (Rat.mul_den_eq_num (P.coeff m)).symm
        rw [hmul]
        ring
      · intro b _ hbm
        simp [hbm]
      · intro hnm
        exact False.elim (hnm hm)
    · rw [Finset.sum_eq_zero]
      · rw [notMem_support_iff.mp hm, mul_zero]
      · intro b hb
        have hbm : b ≠ m := fun h ↦ hm (h ▸ hb)
        simp [hbm]
  -- Step 2: Verify `R ≠ 0` and pull annihilation back through the injection `locToRatFunc`.
  refine ⟨R, ?_, ?_⟩
  · intro hR0
    have h0 : C (D : ℚ) * P = 0 := by simpa [hR0] using hRmap
    have hCD : (C (D : ℚ) : MvPolynomial (Σ i : κ, A i) ℚ) ≠ 0 :=
      C_ne_zero.mpr (Int.cast_ne_zero.mpr hDne)
    exact hPne ((mul_eq_zero.mp h0).resolve_left hCD)
  · apply injective_locToRatFunc A a₀
    rw [map_zero]
    have hcomm :
        locToRatFunc A a₀
          (MvPolynomial.eval₂ (Int.castRingHom (Localization.Away (elimTorusProd A a₀)))
            (elimCoeff A a₀) R) =
        MvPolynomial.aeval
          (fun v : Σ i : κ, A i ↦ locToRatFunc A a₀ (elimCoeff A a₀ v))
          (R.map (Int.castRingHom ℚ)) := by
      rw [MvPolynomial.hom_eval₂, aeval_def, eval₂_map]
      congr 1
      ext n
      simp
    rw [hcomm, hRmap, map_mul, hP0, mul_zero]

private noncomputable def elimLocHom
    (A : κ → Finset (ι → ℤ)) (a₀ : ∀ i : κ, A i)
    (γ : (Σ i : κ, A i) → K) (u : ι → Kˣ) :
    Localization.Away (elimTorusProd A a₀) →+* K :=
  let baseHom : MvPolynomial (ElimVar A a₀) ℤ →+* K :=
    MvPolynomial.eval₂Hom (Int.castRingHom K) fun x : ElimVar A a₀ ↦
      match x with
      | Sum.inl ⟨i, a⟩ => γ ⟨i, a.1⟩
      | Sum.inr j => (u j : K)
  have hunitProd : IsUnit (baseHom (elimTorusProd A a₀)) := by
    unfold elimTorusProd
    rw [map_prod, IsUnit.prod_iff]
    intro j _
    simp [baseHom]
  IsLocalization.Away.lift (elimTorusProd A a₀) hunitProd

private theorem elimLocHom_inr
    (A : κ → Finset (ι → ℤ)) (a₀ : ∀ i : κ, A i)
    (γ : (Σ i : κ, A i) → K) (u : ι → Kˣ) (j : ι) :
    elimLocHom A a₀ γ u ((algebraMap (MvPolynomial (ElimVar A a₀) ℤ)
      (Localization.Away (elimTorusProd A a₀))) (X (Sum.inr j))) = (u j : K) := by
  rw [elimLocHom, IsLocalization.Away.lift_eq]
  simp

private theorem elimLocHom_inl
    (A : κ → Finset (ι → ℤ)) (a₀ : ∀ i : κ, A i)
    (γ : (Σ i : κ, A i) → K) (u : ι → Kˣ) (i : κ) (a : {a : A i // a ≠ a₀ i}) :
    elimLocHom A a₀ γ u ((algebraMap (MvPolynomial (ElimVar A a₀) ℤ)
      (Localization.Away (elimTorusProd A a₀))) (X (Sum.inl ⟨i, a⟩))) = γ ⟨i, a.1⟩ := by
  rw [elimLocHom, IsLocalization.Away.lift_eq]
  simp

private theorem elimLocHom_torusMonomialEval
    (A : κ → Finset (ι → ℤ)) (a₀ : ∀ i : κ, A i)
    (γ : (Σ i : κ, A i) → K) (u : ι → Kˣ) (a : ι → ℤ) :
    elimLocHom A a₀ γ u (torusMonomialEval a (elimTorusUnit A a₀)) =
      torusMonomialEval a u := by
  have hunit_map : ∀ j : ι,
      Units.map (elimLocHom A a₀ γ u).toMonoidHom (elimTorusUnit A a₀ j) = u j := by
    intro j
    ext
    simpa [elimTorusUnit] using elimLocHom_inr A a₀ γ u j
  simp only [torusMonomialEval_def, map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hpow :
      elimLocHom A a₀ γ u (((elimTorusUnit A a₀ j ^ a j :
        (Localization.Away (elimTorusProd A a₀))ˣ) :
        Localization.Away (elimTorusProd A a₀))) =
      (((Units.map (elimLocHom A a₀ γ u).toMonoidHom (elimTorusUnit A a₀ j)) ^ a j : Kˣ) : K) :=
    congrArg Units.val
      (map_zpow (Units.map (elimLocHom A a₀ γ u).toMonoidHom) (elimTorusUnit A a₀ j) (a j))
  rw [hpow, hunit_map j]

private theorem eval_eq_zero_of_elimCoeff_eval_eq_zero
    (A : κ → Finset (ι → ℤ)) (a₀ : ∀ i : κ, A i)
    (R : MvPolynomial (Σ i : κ, A i) ℤ)
    (hR : MvPolynomial.eval₂ (Int.castRingHom (Localization.Away (elimTorusProd A a₀)))
      (elimCoeff A a₀) R = 0)
    (γ : (Σ i : κ, A i) → K) (u : ι → Kˣ)
    (hsol : ∀ i : κ, ∑ a : A i, γ ⟨i, a⟩ * torusMonomialEval a.1 u = 0) :
    MvPolynomial.eval₂ (Int.castRingHom K) γ R = 0 := by
  classical
  let locHom := elimLocHom A a₀ γ u
  -- Step 1: Verify that `locHom` maps every `elimCoeff A a₀ v` to `γ v`.
  have hcoeff_map : ∀ v : Σ i : κ, A i, locHom (elimCoeff A a₀ v) = γ v := by
    rintro ⟨i, a⟩
    by_cases ha : a = a₀ i
    · subst ha
      have h0 :
          γ ⟨i, a₀ i⟩ * torusMonomialEval (a₀ i).1 u +
            ∑ b : {b : A i // b ≠ a₀ i}, γ ⟨i, b.1⟩ * torusMonomialEval b.1.1 u = 0 := by
        have hsum := hsol i
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (a₀ i))] at hsum
        rw [← hsum]
        congr 1
        refine (Finset.sum_subtype (Finset.univ.erase (a₀ i))
          (fun b ↦ by simp)
          (fun b ↦ γ ⟨i, b⟩ * torusMonomialEval b.1 u)).symm
      have hdiv :
          γ ⟨i, a₀ i⟩ =
            -∑ b : {b : A i // b ≠ a₀ i},
              γ ⟨i, b.1⟩ * torusMonomialEval (b.1.1 - (a₀ i).1) u := by
        have hmul :
            torusMonomialEval (a₀ i).1 u *
              (γ ⟨i, a₀ i⟩ + ∑ b : {b : A i // b ≠ a₀ i},
                γ ⟨i, b.1⟩ * torusMonomialEval (b.1.1 - (a₀ i).1) u) = 0 := by
          rw [mul_add, Finset.mul_sum, mul_comm (torusMonomialEval (a₀ i).1 u)]
          convert h0 using 2
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          calc torusMonomialEval (a₀ i).1 u *
                (γ ⟨i, b.1⟩ * torusMonomialEval (b.1.1 - (a₀ i).1) u)
              = γ ⟨i, b.1⟩ *
                  (torusMonomialEval (b.1.1 - (a₀ i).1) u * torusMonomialEval (a₀ i).1 u) := by ring
            _ = γ ⟨i, b.1⟩ * torusMonomialEval b.1.1 u := by rw [torusMonomialEval_sub_mul]
        exact eq_neg_of_add_eq_zero_left
          ((isUnit_torusMonomialEval (a₀ i).1 u).mul_right_eq_zero.mp hmul)
      have hif : elimCoeff A a₀ ⟨i, a₀ i⟩ =
          -∑ b : {b : A i // b ≠ a₀ i},
            algebraMap (MvPolynomial (ElimVar A a₀) ℤ)
              (Localization.Away (elimTorusProd A a₀)) (X (Sum.inl ⟨i, b⟩)) *
              torusMonomialEval (b.1.1 - (a₀ i).1) (elimTorusUnit A a₀) := by
        simp [elimCoeff]
      rw [hif, map_neg, map_sum, hdiv]
      congr 1
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [map_mul, elimLocHom_inl, elimLocHom_torusMonomialEval]
    · have hif : elimCoeff A a₀ ⟨i, a⟩ =
          algebraMap (MvPolynomial (ElimVar A a₀) ℤ)
            (Localization.Away (elimTorusProd A a₀)) (X (Sum.inl ⟨i, ⟨a, ha⟩⟩)) := by
        simp [elimCoeff, ha]
      rw [hif]
      exact elimLocHom_inl A a₀ γ u i ⟨a, ha⟩
  -- Step 2: Push `R = 0` at `elimCoeff` forward through `locHom`.
  have heval_comm :
      locHom (MvPolynomial.eval₂ (Int.castRingHom (Localization.Away (elimTorusProd A a₀)))
        (elimCoeff A a₀) R) =
      MvPolynomial.eval₂ (Int.castRingHom K) γ R := by
    rw [MvPolynomial.hom_eval₂]
    congr 1
    · ext n; simp
    · ext v; exact hcoeff_map v
  rw [← heval_comm, hR, map_zero]

/-- **Sparse mixed resultant elimination theorem**: Given finite variable indices `ι`,
equation indices `κ` with `Fintype.card ι + 1 ≤ Fintype.card κ`, and nonempty finite supports
`A : κ → Finset (ι → ℤ)`, there exists a nonzero integer polynomial
`R : MvPolynomial (Σ i, A i) ℤ` such that for every commutative ring `K` and every coefficient
tuple `γ : (Σ i, A i) → K` that is torus-soluble (`MixedLaurentSoluble A γ`),
`eval₂ (Int.castRingHom K) γ R = 0`. -/
theorem exists_nonzero_sparseEliminant [Fintype κ]
    (A : κ → Finset (ι → ℤ)) (hne : ∀ i : κ, (A i).Nonempty)
    (hcard : Fintype.card ι + 1 ≤ Fintype.card κ) :
    ∃ R : MvPolynomial (Σ i : κ, A i) ℤ,
      R ≠ 0 ∧ ∀ {K : Type*} [CommRing K] (γ : (Σ i : κ, A i) → K),
        MixedLaurentSoluble A γ → MvPolynomial.eval₂ (Int.castRingHom K) γ R = 0 := by
  let a₀ : ∀ i : κ, A i := fun i ↦ ⟨(hne i).choose, (hne i).choose_spec⟩
  obtain ⟨R, hRne, hR0⟩ := exists_nonzero_int_poly_elimCoeff A hcard a₀
  refine ⟨R, hRne, fun {K} _ γ ⟨u, hsol⟩ ↦ ?_⟩
  exact eval_eq_zero_of_elimCoeff_eval_eq_zero A a₀ R hR0 γ u hsol

end EliminationConstruction

end SparseElimination

/-! ### Height-function specialization and open-cone exponent separation -/

section HeightSpecialization

open Polynomial

variable {V : Type*}

/-- Linear pairing `u ↦ ∑ v ∈ u.support, u v * ω v` between a monomial exponent vector
`u : V →₀ ℕ` and a weight function `ω : V → ℕ`. -/
@[expose] def weightPairing (ω : V → ℕ) (u : V →₀ ℕ) : ℕ :=
  ∑ v ∈ u.support, u v * ω v

/-- Definitional unfolding of `PaperLib.MvPolynomial.weightPairing`. -/
theorem weightPairing_def (ω : V → ℕ) (u : V →₀ ℕ) :
    weightPairing ω u = ∑ v ∈ u.support, u v * ω v := rfl

/-- Weight pairing at the zero exponent vector equals `0`. -/
@[simp]
theorem weightPairing_zero (ω : V → ℕ) : weightPairing ω 0 = 0 := by
  simp [weightPairing]

/-- Weight pairing on a single-variable monomial `Finsupp.single v n`. -/
@[simp]
theorem weightPairing_single (ω : V → ℕ) (v : V) (n : ℕ) :
    weightPairing ω (Finsupp.single v n) = n * ω v := by
  change (Finsupp.single v n).sum (fun x k ↦ k * ω x) = n * ω v
  rw [Finsupp.sum_single_index (zero_mul _)]

/-- Weight pairing is additive in the exponent vector. -/
theorem weightPairing_add (ω : V → ℕ) (u₁ u₂ : V →₀ ℕ) :
    weightPairing ω (u₁ + u₂) = weightPairing ω u₁ + weightPairing ω u₂ := by
  change (u₁ + u₂).sum (fun v k ↦ k * ω v) =
    u₁.sum (fun v k ↦ k * ω v) + u₂.sum (fun v k ↦ k * ω v)
  exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

/-- Specializes an integer multivariate polynomial `R : MvPolynomial V ℤ` into a univariate
polynomial `K[X]` over a commutative ring `K` via `γ v ↦ C (κ v) * X ^ ω v`. -/
@[expose] noncomputable def heightSpecPoly {K : Type*} [CommRing K]
    (κ : V → K) (ω : V → ℕ) (R : MvPolynomial V ℤ) : K[X] :=
  MvPolynomial.eval₂ (Int.castRingHom K[X]) (fun v ↦ Polynomial.C (κ v) * Polynomial.X ^ ω v) R

/-- Definitional unfolding of `PaperLib.MvPolynomial.heightSpecPoly`. -/
theorem heightSpecPoly_def {K : Type*} [CommRing K]
    (κ : V → K) (ω : V → ℕ) (R : MvPolynomial V ℤ) :
    heightSpecPoly κ ω R =
      MvPolynomial.eval₂ (Int.castRingHom K[X])
        (fun v ↦ Polynomial.C (κ v) * Polynomial.X ^ ω v) R := rfl

/-- Height specialization of the zero multivariate polynomial equals `0`. -/
@[simp]
theorem heightSpecPoly_zero {K : Type*} [CommRing K] (κ : V → K) (ω : V → ℕ) :
    heightSpecPoly κ ω 0 = 0 := by
  simp [heightSpecPoly]

/-- Height specialization of a constant integer polynomial. -/
theorem heightSpecPoly_C {K : Type*} [CommRing K] (κ : V → K) (ω : V → ℕ) (n : ℤ) :
    heightSpecPoly κ ω (MvPolynomial.C n) = Polynomial.C (n : K) := by
  rw [heightSpecPoly, MvPolynomial.eval₂_C, eq_intCast, Polynomial.C_eq_intCast]

/-- Height specialization of an indeterminate `MvPolynomial.X v`. -/
@[simp]
theorem heightSpecPoly_X {K : Type*} [CommRing K] (κ : V → K) (ω : V → ℕ) (v : V) :
    heightSpecPoly κ ω (MvPolynomial.X v) = Polynomial.C (κ v) * Polynomial.X ^ ω v := by
  simp [heightSpecPoly]

/-- Height specialization respects polynomial addition. -/
@[simp]
theorem heightSpecPoly_add {K : Type*} [CommRing K] (κ : V → K) (ω : V → ℕ)
    (p q : MvPolynomial V ℤ) :
    heightSpecPoly κ ω (p + q) = heightSpecPoly κ ω p + heightSpecPoly κ ω q := by
  simp [heightSpecPoly]

/-- Height specialization respects polynomial multiplication. -/
@[simp]
theorem heightSpecPoly_mul {K : Type*} [CommRing K] (κ : V → K) (ω : V → ℕ)
    (p q : MvPolynomial V ℤ) :
    heightSpecPoly κ ω (p * q) = heightSpecPoly κ ω p * heightSpecPoly κ ω q := by
  simp [heightSpecPoly]

/-- Evaluating `heightSpecPoly κ ω R` at `t : K` equals evaluating `R` at the specialized
coefficients `fun v ↦ κ v * t ^ ω v`. -/
@[simp]
theorem eval_heightSpecPoly {K : Type*} [CommRing K]
    (κ : V → K) (ω : V → ℕ) (R : MvPolynomial V ℤ) (t : K) :
    (heightSpecPoly κ ω R).eval t =
      MvPolynomial.eval₂ (Int.castRingHom K) (fun v ↦ κ v * t ^ ω v) R := by
  change (Polynomial.evalRingHom t)
      (MvPolynomial.eval₂ (Int.castRingHom K[X])
        (fun v ↦ Polynomial.C (κ v) * Polynomial.X ^ ω v) R) =
    MvPolynomial.eval₂ (Int.castRingHom K) (fun v ↦ κ v * t ^ ω v) R
  rw [MvPolynomial.hom_eval₂]
  congr 1
  · ext n; simp
  · ext v; simp

private theorem prod_heightSpec_monomial {K : Type*} [CommRing K]
    (κ : V → K) (ω : V → ℕ) (u : V →₀ ℕ) :
    (∏ v ∈ u.support, (Polynomial.C (κ v) * Polynomial.X ^ ω v) ^ u v) =
      Polynomial.C (∏ v ∈ u.support, κ v ^ u v) * Polynomial.X ^ weightPairing ω u := by
  simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, weightPairing]
  congr 2
  refine Finset.sum_congr rfl fun v _ ↦ Nat.mul_comm _ _

/-- If `R : MvPolynomial V ℤ` is nonzero, `κ v ≠ 0` for all `v`, and `weightPairing ω` is
injective on `R.support` over an integral domain `K` of characteristic zero, then
`heightSpecPoly κ ω R` is a nonzero univariate polynomial in `K[X]`. -/
theorem heightSpecPoly_ne_zero_of_injOn {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    {κ : V → K} (hκ : ∀ v, κ v ≠ 0) {ω : V → ℕ}
    {R : MvPolynomial V ℤ} (hR : R ≠ 0)
    (hinj : Set.InjOn (weightPairing ω) (R.support : Set (V →₀ ℕ))) :
    heightSpecPoly κ ω R ≠ 0 := by
  classical
  obtain ⟨u₀, hu₀⟩ := MvPolynomial.support_nonempty.mpr hR
  intro hzero
  have hcoeff := congrArg (Polynomial.lcoeff K (weightPairing ω u₀)) hzero
  simp only [heightSpecPoly, eval₂_eq, map_zero, map_sum, Polynomial.lcoeff_apply] at hcoeff
  have hterm : ∀ u ∈ R.support,
      ((Int.castRingHom K[X]) (R.coeff u) *
        ∏ v ∈ u.support, (Polynomial.C (κ v) * Polynomial.X ^ ω v) ^ u v).coeff
        (weightPairing ω u₀) =
      if u = u₀ then (R.coeff u : K) * ∏ v ∈ u.support, κ v ^ u v else 0 := by
    intro u hu
    rw [prod_heightSpec_monomial]
    have hint : (Int.castRingHom K[X]) (R.coeff u) = Polynomial.C (R.coeff u : K) := by
      simp [eq_intCast]
    rw [hint, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
    split_ifs with hpair heq heq
    · subst heq; rfl
    · exfalso; exact heq (hinj hu hu₀ hpair.symm)
    · exfalso; exact hpair (congrArg (weightPairing ω) heq.symm)
    · rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' R.support u₀] at hcoeff
  simp only [hu₀, ↓reduceIte, mul_eq_zero, Int.cast_eq_zero, Finset.prod_eq_zero_iff,
    pow_eq_zero_iff'] at hcoeff
  rcases hcoeff with hRu₀ | ⟨v, _, hv0, _⟩
  · exact (MvPolynomial.mem_support_iff.mp hu₀) hRu₀
  · exact hκ v hv0

/-- Over an integral domain `K` of characteristic zero, if `ω` separates the support of a sparse
eliminant `R` and `κ` has nonzero entries, then only finitely many `t : K` make the `t`-deformed
mixed Laurent system torus-soluble. -/
theorem finite_torusSoluble_heightSpec {ι κ₀ K : Type*} [Fintype ι] [CommRing K] [IsDomain K]
    [CharZero K] {A : κ₀ → Finset (ι → ℤ)}
    {R : MvPolynomial (Σ i : κ₀, A i) ℤ} (hR : R ≠ 0)
    (hR_elim : ∀ (γ : (Σ i : κ₀, A i) → K),
      MixedLaurentSoluble A γ → MvPolynomial.eval₂ (Int.castRingHom K) γ R = 0)
    {κ : (Σ i : κ₀, A i) → K} (hκ : ∀ v, κ v ≠ 0) {ω : (Σ i : κ₀, A i) → ℕ}
    (hinj : Set.InjOn (weightPairing ω) (R.support : Set ((Σ i : κ₀, A i) →₀ ℕ))) :
    {t : K | MixedLaurentSoluble A (fun v ↦ κ v * t ^ ω v)}.Finite := by
  have hp : heightSpecPoly κ ω R ≠ 0 := heightSpecPoly_ne_zero_of_injOn hκ hR hinj
  refine (Multiset.finite_toSet (heightSpecPoly κ ω R).roots).subset fun t ht ↦ ?_
  rw [Set.mem_ofPred_eq] at ht ⊢
  rw [Polynomial.mem_roots hp, Polynomial.IsRoot, eval_heightSpecPoly]
  exact hR_elim (fun v ↦ κ v * t ^ ω v) ht

private theorem continuous_finset_linear (u : V →₀ ℕ) :
    Continuous (fun w : V → ℝ ↦ ∑ v ∈ u.support, (u v : ℝ) * w v) := by
  classical
  induction u.support using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have heq : (fun w : V → ℝ ↦ ∑ v ∈ insert a s, (u v : ℝ) * w v) =
        fun w : V → ℝ ↦ (u a : ℝ) * w a + ∑ v ∈ s, (u v : ℝ) * w v := by
      ext w
      exact Finset.sum_insert ha
    rw [heq]
    exact (continuous_const.mul (continuous_apply a)).add ih

private theorem isClosed_weightHyperplane (p : (V →₀ ℕ) × (V →₀ ℕ)) :
    IsClosed {w : V → ℝ | ∑ v ∈ p.1.support, (p.1 v : ℝ) * w v =
      ∑ v ∈ p.2.support, (p.2 v : ℝ) * w v} :=
  isClosed_eq (continuous_finset_linear p.1) (continuous_finset_linear p.2)

private theorem interior_weightHyperplane_eq_empty [Finite V]
    {p : (V →₀ ℕ) × (V →₀ ℕ)} (hpne : p.1 ≠ p.2) :
    interior {w : V → ℝ | ∑ v ∈ p.1.support, (p.1 v : ℝ) * w v =
      ∑ v ∈ p.2.support, (p.2 v : ℝ) * w v} = ∅ := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨v₀, hv₀⟩ := DFunLike.ne_iff.mp hpne
  rw [Set.eq_empty_iff_forall_notMem]
  intro w hw
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hw
  obtain ⟨δ, hδ, hball'⟩ := hw
  let w' : V → ℝ := Function.update w v₀ (w v₀ + δ / 2)
  have hw'_dist : dist w' w < δ := by
    rw [dist_pi_lt_iff hδ]
    intro v
    by_cases hv : v = v₀
    · subst hv
      simp only [w', Function.update_self, Real.dist_eq, add_sub_cancel_left,
        abs_of_pos (half_pos hδ), half_lt_self hδ]
    · simp [w', hv, hδ]
  have hw'_mem : ∑ v ∈ p.1.support, (p.1 v : ℝ) * w' v =
      ∑ v ∈ p.2.support, (p.2 v : ℝ) * w' v := hball' hw'_dist
  have hw_mem : ∑ v ∈ p.1.support, (p.1 v : ℝ) * w v =
      ∑ v ∈ p.2.support, (p.2 v : ℝ) * w v := hball' (Metric.mem_ball_self hδ)
  have hfull : ∀ u : V →₀ ℕ,
      ∑ v ∈ u.support, (u v : ℝ) * w' v =
        (∑ v ∈ u.support, (u v : ℝ) * w v) + (u v₀ : ℝ) * (δ / 2) := by
    intro u
    change u.sum (fun v c ↦ (c : ℝ) * w' v) =
      u.sum (fun v c ↦ (c : ℝ) * w v) + (u v₀ : ℝ) * (δ / 2)
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
      Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    have hsplit : ∀ v : V, (u v : ℝ) * w' v =
        (u v : ℝ) * w v + if v = v₀ then (u v₀ : ℝ) * (δ / 2) else 0 := by
      intro v
      by_cases hv : v = v₀
      · subst hv; simp [w']; ring
      · simp [w', hv]
    simp [hsplit, Finset.sum_add_distrib]
  rw [hfull p.1, hfull p.2, hw_mem, add_right_inj, mul_eq_mul_right_iff, Nat.cast_inj] at hw'_mem
  rcases hw'_mem with hval | hδ0
  · exact hv₀ hval
  · linarith

private theorem exists_open_sdiff_hyperplanes_nonempty [Finite V]
    {U : Set (V → ℝ)} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (s : Finset ((V →₀ ℕ) × (V →₀ ℕ))) (hs : ∀ p ∈ s, p.1 ≠ p.2) :
    (U \ ⋃ p ∈ s, {w : V → ℝ | ∑ v ∈ p.1.support, (p.1 v : ℝ) * w v =
      ∑ v ∈ p.2.support, (p.2 v : ℝ) * w v}).Nonempty := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using hU_ne
  | @insert p s _ ih =>
    have hps : ∀ q ∈ s, q.1 ≠ q.2 := fun q hq ↦ hs q (Finset.mem_insert_of_mem hq)
    have hpne : p.1 ≠ p.2 := hs p (Finset.mem_insert_self p s)
    let W := U \ ⋃ q ∈ s, {w : V → ℝ | ∑ v ∈ q.1.support, (q.1 v : ℝ) * w v =
      ∑ v ∈ q.2.support, (q.2 v : ℝ) * w v}
    have hW_open : IsOpen W :=
      hU_open.sdiff (isClosed_biUnion_finset fun q _ ↦ isClosed_weightHyperplane q)
    have hW_ne : W.Nonempty := ih hps
    have hnot_sub : ¬ W ⊆ {w : V → ℝ | ∑ v ∈ p.1.support, (p.1 v : ℝ) * w v =
        ∑ v ∈ p.2.support, (p.2 v : ℝ) * w v} := by
      intro hsub
      have hsub_int := interior_maximal hsub hW_open
      rw [interior_weightHyperplane_eq_empty hpne, Set.subset_empty_iff] at hsub_int
      exact hW_ne.ne_empty hsub_int
    rw [Set.not_subset] at hnot_sub
    obtain ⟨w, hwW, hwHp⟩ := hnot_sub
    refine ⟨w, ?_⟩
    simp only [W, Finset.set_biUnion_insert, Set.mem_sdiff, Set.mem_union, not_or] at hwW ⊢
    exact ⟨hwW.1, hwHp, hwW.2⟩

private theorem exists_int_mem_openCone_injOn [Finite V]
    {U : Set (V → ℝ)} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_smul : ∀ {c : ℝ}, 0 < c → ∀ {w : V → ℝ}, w ∈ U → (fun v ↦ c * w v) ∈ U)
    (S : Finset (V →₀ ℕ)) :
    ∃ q : V → ℤ, (fun v ↦ (q v : ℝ)) ∈ U ∧
      Set.InjOn (fun u : V →₀ ℕ ↦ ∑ v ∈ u.support, (u v : ℤ) * q v) (S : Set (V →₀ ℕ)) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let pairs : Finset ((V →₀ ℕ) × (V →₀ ℕ)) := (S ×ˢ S).filter (fun p ↦ p.1 ≠ p.2)
  let bad : Set (V → ℝ) :=
    ⋃ p ∈ pairs, {w : V → ℝ | ∑ v ∈ p.1.support, (p.1 v : ℝ) * w v =
      ∑ v ∈ p.2.support, (p.2 v : ℝ) * w v}
  have hbad_closed : IsClosed bad :=
    isClosed_biUnion_finset fun p _ ↦ isClosed_weightHyperplane p
  have hgood_ne : (U \ bad).Nonempty :=
    exists_open_sdiff_hyperplanes_nonempty hU_open hU_ne pairs
      fun p hp ↦ (Finset.mem_filter.mp hp).2
  have hgood_open : IsOpen (U \ bad) := hU_open.sdiff hbad_closed
  obtain ⟨w₁, hw₁U, hw₁bad⟩ := hgood_ne
  rw [Metric.isOpen_iff] at hgood_open
  obtain ⟨r, hr, hball_good⟩ := hgood_open w₁ ⟨hw₁U, hw₁bad⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / r)
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans (one_div_pos.mpr hr) hN
  let q : V → ℤ := fun v ↦ ⌊(N : ℝ) * w₁ v⌋
  let w₂ : V → ℝ := fun v ↦ (q v : ℝ) / (N : ℝ)
  have hw₂_dist : dist w₂ w₁ < r := by
    rw [dist_pi_lt_iff hr]
    intro v
    have hfloor1 : (q v : ℝ) ≤ (N : ℝ) * w₁ v := Int.floor_le _
    have hfloor2 : (N : ℝ) * w₁ v - 1 < (q v : ℝ) := Int.sub_one_lt_floor _
    rw [Real.dist_eq, abs_lt]
    constructor
    · have h1 : -1 / (N : ℝ) < ((q v : ℝ) - (N : ℝ) * w₁ v) / (N : ℝ) :=
        div_lt_div_of_pos_right (by linarith) hN_pos
      have hrN : 1 / (N : ℝ) < r := by
        rw [div_lt_iff₀ hN_pos]
        have h1' : 1 < (N : ℝ) * r := (div_lt_iff₀ hr).mp hN
        linarith
      calc -r < -(1 / (N : ℝ)) := neg_lt_neg hrN
        _ = -1 / (N : ℝ) := by ring
        _ < ((q v : ℝ) - (N : ℝ) * w₁ v) / (N : ℝ) := h1
        _ = w₂ v - w₁ v := by
          dsimp [w₂]; field_simp [hN_pos.ne']
    · have h2 : ((q v : ℝ) - (N : ℝ) * w₁ v) / (N : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hN_pos.le
      calc w₂ v - w₁ v = ((q v : ℝ) - (N : ℝ) * w₁ v) / (N : ℝ) := by
            dsimp [w₂]; field_simp [hN_pos.ne']
        _ ≤ 0 := h2
        _ < r := hr
  obtain ⟨hw₂U, hw₂bad⟩ := hball_good hw₂_dist
  refine ⟨q, ?_, ?_⟩
  · have heq : (fun v ↦ (q v : ℝ)) = (fun v ↦ (N : ℝ) * w₂ v) := by
      ext v; dsimp [w₂]; field_simp [hN_pos.ne']
    rw [heq]
    exact hU_smul hN_pos hw₂U
  · intro u₁ hu₁ u₂ hu₂ heq
    by_contra hne
    apply hw₂bad
    simp only [bad, pairs, Set.mem_iUnion, Finset.mem_filter, Finset.mem_product, Set.mem_ofPred_eq]
    refine ⟨(u₁, u₂), ⟨⟨hu₁, hu₂⟩, hne⟩, ?_⟩
    have heqR : ((∑ v ∈ u₁.support, (u₁ v : ℤ) * q v : ℤ) : ℝ) =
        ((∑ v ∈ u₂.support, (u₂ v : ℤ) * q v : ℤ) : ℝ) := congrArg Int.cast heq
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] at heqR
    calc ∑ v ∈ u₁.support, (u₁ v : ℝ) * w₂ v
        = (∑ v ∈ u₁.support, (u₁ v : ℝ) * (q v : ℝ)) * (N : ℝ)⁻¹ := by
          simp only [w₂, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
      _ = (∑ v ∈ u₂.support, (u₂ v : ℝ) * (q v : ℝ)) * (N : ℝ)⁻¹ := by rw [heqR]
      _ = ∑ v ∈ u₂.support, (u₂ v : ℝ) * w₂ v := by
          simp only [w₂, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]

/-- Any nonempty open set `U ⊆ (V → ℝ)` (with `V` finite) that is invariant under positive real
scaling and shifts by the all-ones vector contains a nonnegative integer height vector
`ω : V → ℕ` whose linear pairing `weightPairing ω` is injective on any given finite set `S`
of exponent vectors. -/
theorem exists_nat_mem_openCone_injOn [Finite V]
    {U : Set (V → ℝ)} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_smul : ∀ {c : ℝ}, 0 < c → ∀ {w : V → ℝ}, w ∈ U → (fun v ↦ c * w v) ∈ U)
    (hU_shift : ∀ (c : ℝ) {w : V → ℝ}, w ∈ U → (fun v ↦ w v + c) ∈ U)
    (S : Finset (V →₀ ℕ)) :
    ∃ ω : V → ℕ, (fun v ↦ (ω v : ℝ)) ∈ U ∧ Set.InjOn (weightPairing ω) (S : Set (V →₀ ℕ)) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  -- Step 1: Obtain an integer weight vector `q ∈ U` whose pairing separates `S`.
  obtain ⟨q, hqU, hq_inj⟩ := exists_int_mem_openCone_injOn hU_open hU_ne hU_smul S
  -- Step 2: Shift `q` by a large positive multiple `B` of the all-ones vector so `ω ≥ 0`.
  let B : ℕ := 2 * S.sup (fun u ↦ (∑ v ∈ u.support, (u v : ℤ) * q v).natAbs) +
    Finset.univ.sup (fun v : V ↦ (q v).natAbs) + 1
  let ω : V → ℕ := fun v ↦ (q v + (B : ℤ)).toNat
  have hω_cast : ∀ v : V, (ω v : ℤ) = q v + (B : ℤ) := by
    intro v
    dsimp [ω]
    rw [Int.toNat_of_nonneg]
    have hle : (q v).natAbs ≤ B := by
      have h1 : (q v).natAbs ≤ Finset.univ.sup (fun w : V ↦ (q w).natAbs) :=
        Finset.le_sup (f := fun w : V ↦ (q w).natAbs) (Finset.mem_univ v)
      omega
    have hneg : -(B : ℤ) ≤ q v := by
      have habs := neg_abs_le (q v)
      have habs2 : |q v| = ((q v).natAbs : ℤ) := Int.abs_eq_natAbs (q v)
      omega
    linarith
  -- Step 3: Verify `ω ∈ U` and injectivity of `weightPairing ω` on `S`.
  refine ⟨ω, ?_, ?_⟩
  · have heq : (fun v ↦ (ω v : ℝ)) = (fun v ↦ (q v : ℝ) + (B : ℝ)) := by
      ext v
      have h := congrArg (Int.cast (R := ℝ)) (hω_cast v)
      simpa using h
    rw [heq]
    exact hU_shift (B : ℝ) hqU
  · intro u₁ hu₁ u₂ hu₂ heq
    have heqZ : (weightPairing ω u₁ : ℤ) = (weightPairing ω u₂ : ℤ) := congrArg Nat.cast heq
    simp only [weightPairing_def, Nat.cast_sum, Nat.cast_mul, hω_cast, mul_add,
      Finset.sum_add_distrib, ← Finset.sum_mul] at heqZ
    by_cases hdeg : (∑ v ∈ u₁.support, (u₁ v : ℤ)) = ∑ v ∈ u₂.support, (u₂ v : ℤ)
    · rw [hdeg, add_left_inj] at heqZ
      exact hq_inj hu₁ hu₂ heqZ
    · exfalso
      have hdiff :
          ((∑ v ∈ u₂.support, (u₂ v : ℤ)) - ∑ v ∈ u₁.support, (u₁ v : ℤ)) * (B : ℤ) =
            (∑ v ∈ u₁.support, (u₁ v : ℤ) * q v) - ∑ v ∈ u₂.support, (u₂ v : ℤ) * q v := by
        linarith
      have habs := congrArg Int.natAbs hdiff
      rw [Int.natAbs_mul, Int.natAbs_natCast] at habs
      have hne0 : (∑ v ∈ u₂.support, (u₂ v : ℤ)) - ∑ v ∈ u₁.support, (u₁ v : ℤ) ≠ 0 :=
        sub_ne_zero.mpr (Ne.symm hdeg)
      have hpos1 : 1 ≤ ((∑ v ∈ u₂.support, (u₂ v : ℤ)) - ∑ v ∈ u₁.support, (u₁ v : ℤ)).natAbs :=
        Int.natAbs_pos.mpr hne0
      have hb1 : (∑ v ∈ u₁.support, (u₁ v : ℤ) * q v).natAbs ≤
          S.sup (fun u ↦ (∑ v ∈ u.support, (u v : ℤ) * q v).natAbs) :=
        Finset.le_sup (f := fun u ↦ (∑ v ∈ u.support, (u v : ℤ) * q v).natAbs) hu₁
      have hb2 : (∑ v ∈ u₂.support, (u₂ v : ℤ) * q v).natAbs ≤
          S.sup (fun u ↦ (∑ v ∈ u.support, (u v : ℤ) * q v).natAbs) :=
        Finset.le_sup (f := fun u ↦ (∑ v ∈ u.support, (u v : ℤ) * q v).natAbs) hu₂
      have htri : ((∑ v ∈ u₁.support, (u₁ v : ℤ) * q v) -
          ∑ v ∈ u₂.support, (u₂ v : ℤ) * q v).natAbs ≤
          (∑ v ∈ u₁.support, (u₁ v : ℤ) * q v).natAbs +
          (∑ v ∈ u₂.support, (u₂ v : ℤ) * q v).natAbs :=
        Int.natAbs_sub_le _ _
      have hmulB : B ≤ ((∑ v ∈ u₂.support, (u₂ v : ℤ)) -
          ∑ v ∈ u₁.support, (u₁ v : ℤ)).natAbs * B :=
        Nat.le_mul_of_pos_left B hpos1
      omega

end HeightSpecialization

end PaperLib.MvPolynomial

section NonVacuity

private example :
    ∃ R : MvPolynomial (Σ _ : Fin 2, ({![(0 : ℤ)], ![1]} : Finset (Fin 1 → ℤ))) ℤ,
      R ≠ 0 ∧ ∀ {K : Type} [CommRing K]
        (γ : (Σ _ : Fin 2, ({![(0 : ℤ)], ![1]} : Finset (Fin 1 → ℤ))) → K),
        PaperLib.MvPolynomial.MixedLaurentSoluble
          (fun _ : Fin 2 ↦ ({![(0 : ℤ)], ![1]} : Finset (Fin 1 → ℤ))) γ →
        MvPolynomial.eval₂ (Int.castRingHom K) γ R = 0 :=
  PaperLib.MvPolynomial.exists_nonzero_sparseEliminant
    (fun _ : Fin 2 ↦ ({![(0 : ℤ)], ![1]} : Finset (Fin 1 → ℤ)))
    (fun _ ↦ ⟨![0], by simp⟩) (by decide)

private example :
    ∃ ω : Fin 2 → ℕ, (fun v ↦ (ω v : ℝ)) ∈ {w : Fin 2 → ℝ | w 0 < w 1} ∧
      Set.InjOn (PaperLib.MvPolynomial.weightPairing ω)
        (({Finsupp.single 0 1, Finsupp.single 1 1} : Finset (Fin 2 →₀ ℕ)) : Set (Fin 2 →₀ ℕ)) :=
  PaperLib.MvPolynomial.exists_nat_mem_openCone_injOn
    (isOpen_lt (continuous_apply 0) (continuous_apply 1))
    ⟨![0, 1], by norm_num⟩
    (fun {c} hc {_} hw ↦ mul_lt_mul_of_pos_left hw hc)
    (fun c {_} hw ↦ add_lt_add_left hw c)
    {Finsupp.single 0 1, Finsupp.single 1 1}

private example :
    ∃ (ω : Fin 2 → ℕ),
      PaperLib.MvPolynomial.heightSpecPoly (fun _ : Fin 2 ↦ (1 : ℚ)) ω
        (MvPolynomial.X 0 - MvPolynomial.X 1) ≠ 0 := by
  refine ⟨![0, 1],
    PaperLib.MvPolynomial.heightSpecPoly_ne_zero_of_injOn (fun _ ↦ one_ne_zero) ?_ ?_⟩
  · intro h
    have h0 := congrArg (fun p : MvPolynomial (Fin 2) ℤ ↦ p.coeff (Finsupp.single 0 1)) h
    have hneq : (Finsupp.single (1 : Fin 2) 1) ≠ Finsupp.single 0 1 := by
      intro heq
      have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) heq
      norm_num at this
    simp [MvPolynomial.coeff_X, hneq] at h0
  · intro u₁ hu₁ u₂ hu₂ heq
    have hsub :
        (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ).support ⊆
          ({Finsupp.single 0 1, Finsupp.single 1 1} : Finset (Fin 2 →₀ ℕ)) := by
      intro u hu
      rcases Finset.mem_union.mp (Finsupp.support_sub hu) with h0 | h1
      · have h0' := Finset.mem_singleton.mp (MvPolynomial.support_X.subset h0)
        simp [h0']
      · have h1' := Finset.mem_singleton.mp (MvPolynomial.support_X.subset h1)
        simp [h1']
    have h1 := hsub hu₁
    have h2 := hsub hu₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp at heq ⊢

end NonVacuity
