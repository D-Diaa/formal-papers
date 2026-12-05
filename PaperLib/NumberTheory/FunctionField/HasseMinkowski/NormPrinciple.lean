/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldCoeff
public import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.BaseChange
public import TauCeti.NumberTheory.LocalField.QuadraticForm.Hasse

import PaperLib.FieldTheory.FunctionField.WeilReciprocity
import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldSupport
import Mathlib.Data.Finsupp.Encodable
import Mathlib.FieldTheory.Finite.Extension
import TauCeti.FieldTheory.FunctionField.Different.Divisor
import TauCeti.FieldTheory.FunctionField.Place.Extension.Equiv
import TauCeti.NumberTheory.HilbertSymbol.Henselian
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Formula
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Global Norm Principles, Global Square Theorem, and Hilbert Reciprocity for Function Fields

Under standard Lean axioms, global pillars for Hasse–Minkowski over any global function field `F /
k`
(`TauCeti.IsFunctionField k F`, `[Finite k]`, `(2 : F) ≠ 0`), in arbitrary universes:
1. Local Hilbert symbol (`placeHilbertSymbol`) and local Hasse invariant (`placeLocalHasse`).
2. Injectivity of `ffMultiplicativeToIdeleH2`, cyclic Hasse norm theorem (`cyclicHasseNorm`),
   and quadratic norm local-global principle.
3. Global square theorem (`isSquare_iff_forall_place_completion`).
4. Global Hilbert reciprocity (`finprod_placeHilbertSymbol_eq_one`) and Hasse product formula
   (`finprod_placeLocalHasse_eq_one`), via Weil reciprocity and weak approximation.
-/

public section

noncomputable section

open CategoryTheory Polynomial IntermediateField
open scoped ValuativeRel TensorProduct BigOperators

namespace TauCeti.FunctionField

universe u v w

open TauCeti.ClassFieldTheory

/-! ### 1. Placewise local Hilbert symbol and local Hasse invariant -/

section PlaceHilbertSymbol

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The local Hilbert symbol `(a, b)_P ∈ ℤˣ` of two nonzero elements of `F` at a place
`P : Place k F`, defined via `TauCeti.hilbertSymbol` in the completion `P.Completion`. -/
def placeHilbertSymbol (P : Place k F) (a b : Fˣ) : ℤˣ :=
  TauCeti.hilbertSymbol (Units.map (P.completionEmbedding : F →* P.Completion) a)
    (Units.map (P.completionEmbedding : F →* P.Completion) b)

/-- Unfolding lemma for `placeHilbertSymbol`. -/
theorem placeHilbertSymbol_def (P : Place k F) (a b : Fˣ) :
    placeHilbertSymbol P a b = TauCeti.hilbertSymbol
      (Units.map (P.completionEmbedding : F →* P.Completion) a)
      (Units.map (P.completionEmbedding : F →* P.Completion) b) := by rfl

/-- The local Hilbert symbol at `P` is `1` iff `b = x² - a y²` is solvable in `P.Completion`. -/
theorem placeHilbertSymbol_eq_one_iff (P : Place k F) (a b : Fˣ) :
    placeHilbertSymbol P a b = 1 ↔ ∃ x y : P.Completion,
      P.completionEmbedding (b : F) = x ^ 2 - P.completionEmbedding (a : F) * y ^ 2 := by
  simpa [placeHilbertSymbol_def] using TauCeti.hilbertSymbol_eq_one_iff
    (Units.map (P.completionEmbedding : F →* P.Completion) a)
    (Units.map (P.completionEmbedding : F →* P.Completion) b)

/-- `(a, b)_P = -1` iff `b = x² - a y²` has no solution in `P.Completion`. -/
theorem placeHilbertSymbol_eq_neg_one_iff (P : Place k F) (a b : Fˣ) :
    placeHilbertSymbol P a b = -1 ↔ ¬ ∃ x y : P.Completion,
      P.completionEmbedding (b : F) = x ^ 2 - P.completionEmbedding (a : F) * y ^ 2 := by
  simpa [placeHilbertSymbol_def] using TauCeti.hilbertSymbol_eq_neg_one_iff
    (Units.map (P.completionEmbedding : F →* P.Completion) a)
    (Units.map (P.completionEmbedding : F →* P.Completion) b)

@[simp] theorem placeHilbertSymbol_one_right (P : Place k F) (a : Fˣ) :
    placeHilbertSymbol P a 1 = 1 := by simp [placeHilbertSymbol_def]

@[simp] theorem placeHilbertSymbol_neg_self (P : Place k F) (a : Fˣ) :
    placeHilbertSymbol P a (-a) = 1 := by simp [placeHilbertSymbol_def]

/-- Self-evaluation identity `(a, a)_P = (a, -1)_P` for `placeHilbertSymbol`. -/
theorem placeHilbertSymbol_self (P : Place k F) (a : Fˣ) :
    placeHilbertSymbol P a a = placeHilbertSymbol P a (-1) := by
  simp [placeHilbertSymbol_def, TauCeti.hilbertSymbol_self]

@[simp] theorem placeHilbertSymbol_mul_sq_left (P : Place k F) (a b c : Fˣ) :
    placeHilbertSymbol P (a * c ^ 2) b = placeHilbertSymbol P a b := by
  simp [placeHilbertSymbol_def, map_mul, map_pow]

@[simp] theorem placeHilbertSymbol_mul_sq_right (P : Place k F) (a b c : Fˣ) :
    placeHilbertSymbol P a (b * c ^ 2) = placeHilbertSymbol P a b := by
  simp [placeHilbertSymbol_def, map_mul, map_pow]

@[simp] theorem placeHilbertSymbol_inv_left (P : Place k F) (a b : Fˣ) :
    placeHilbertSymbol P a⁻¹ b = placeHilbertSymbol P a b := by simp [placeHilbertSymbol_def]

@[simp] theorem placeHilbertSymbol_inv_right (P : Place k F) (a b : Fˣ) :
    placeHilbertSymbol P a b⁻¹ = placeHilbertSymbol P a b := by simp [placeHilbertSymbol_def]

/-- If `b` is a square in `Fˣ`, then `(a, b)_P = 1`. -/
theorem placeHilbertSymbol_eq_one_of_isSquare_right (P : Place k F) (a : Fˣ) {b : Fˣ}
    (hb : IsSquare b) : placeHilbertSymbol P a b = 1 :=
  TauCeti.hilbertSymbol_eq_one_of_isSquare_right _ (hb.map (Units.map _))

@[simp] theorem placeHilbertSymbol_sq_right (P : Place k F) (a c : Fˣ) :
    placeHilbertSymbol P a (c ^ 2) = 1 := placeHilbertSymbol_eq_one_of_isSquare_right P a ⟨c, sq c⟩

/-- Nonvanishing of `2` transfers from `F` to every completion `P.Completion`. -/
theorem two_ne_zero_completion (P : Place k F) (h2 : (2 : F) ≠ 0) : (2 : P.Completion) ≠ 0 :=
  fun h ↦ h2 (P.completionEmbedding.injective (by rw [map_ofNat, map_zero]; exact h))

/-- Symmetry `(a, b)_P = (b, a)_P` of the local Hilbert symbol when `(2 : F) ≠ 0`. -/
theorem placeHilbertSymbol_comm (h2 : (2 : F) ≠ 0) (P : Place k F) (a b : Fˣ) :
    placeHilbertSymbol P a b = placeHilbertSymbol P b a := by
  let _ := invertibleOfNonzero (two_ne_zero_completion P h2); exact TauCeti.hilbertSymbol_comm _ _

/-- If `a` is a square in `Fˣ` and `(2 : F) ≠ 0`, then `(a, b)_P = 1`. -/
theorem placeHilbertSymbol_eq_one_of_isSquare_left (h2 : (2 : F) ≠ 0) (P : Place k F) {a : Fˣ}
    (ha : IsSquare a) (b : Fˣ) : placeHilbertSymbol P a b = 1 := by
  let _ := invertibleOfNonzero (two_ne_zero_completion P h2)
  exact TauCeti.hilbertSymbol_eq_one_of_isSquare_left (ha.map (Units.map _)) _

@[simp] theorem placeHilbertSymbol_one_left (h2 : (2 : F) ≠ 0) (P : Place k F) (b : Fˣ) :
    placeHilbertSymbol P 1 b = 1 := placeHilbertSymbol_eq_one_of_isSquare_left h2 P IsSquare.one b

@[simp] theorem placeHilbertSymbol_sq_left (h2 : (2 : F) ≠ 0) (P : Place k F) (c b : Fˣ) :
    placeHilbertSymbol P (c ^ 2) b = 1 :=
  placeHilbertSymbol_eq_one_of_isSquare_left h2 P ⟨c, sq c⟩ b

private lemma mem_integer_of_ord_eq_zero (P : Place k F) {a : Fˣ} (ha : P.ord (a : F) = 0) :
    ∃ u : 𝒪[P.Completion]ˣ,
      Units.map (Subring.subtype 𝒪[P.Completion] : 𝒪[P.Completion] →* P.Completion) u =
        Units.map (P.completionEmbedding : F →* P.Completion) a := by
  have hmem (z : Fˣ) (hz : P.ord (z : F) = 0) :
      P.completionEmbedding (z : F) ∈ 𝒪[P.Completion] := by
    rw [integer_eq_completionIntegers, ValuationSubring.mem_toSubring,
      P.completionPlace.mem_integers_iff_ord_nonneg, P.ord_completionEmbedding, hz]
  refine ⟨Units.mkOfMulEqOne ⟨_, hmem a ha⟩
    ⟨_, hmem a⁻¹ (by rw [Units.val_inv_eq_inv_val, P.ord_inv, ha, neg_zero])⟩
    (Subtype.ext (by rw [Subring.coe_mul, ← map_mul, Units.mul_inv, map_one]; rfl)),
    Units.ext (by simp)⟩

private lemma isUnit_two_completionIntegers (P : Place k F) (h2 : (2 : F) ≠ 0) :
    IsUnit (2 : 𝒪[P.Completion]) := by
  have hord2 : P.ord (2 : F) = 0 := by
    rw [← map_ofNat (algebraMap k F) 2]
    exact P.ord_eq_zero_of_isAlgebraic (isAlgebraic_algebraMap (2 : k))
  obtain ⟨u, hu⟩ := mem_integer_of_ord_eq_zero P (a := Units.mk0 (2 : F) h2) (by simpa using hord2)
  exact (Subtype.ext ((congrArg Units.val hu).trans (map_ofNat P.completionEmbedding 2)) :
    (u : 𝒪[P.Completion]) = 2) ▸ u.isUnit

section FiniteConst

variable [hfin : Finite k] (hF : IsFunctionField k F) (h2 : (2 : F) ≠ 0)
include hfin hF h2

/-- Left multiplicativity `(a * b, c)_P = (a, c)_P * (b, c)_P` of `placeHilbertSymbol`. -/
theorem placeHilbertSymbol_mul_left (P : Place k F) (a b c : Fˣ) :
    placeHilbertSymbol P (a * b) c = placeHilbertSymbol P a c * placeHilbertSymbol P b c := by
  have _ := isNonarchimedeanLocalField_completion hF P
  let f := Units.map (P.completionEmbedding : F →* P.Completion)
  simpa [placeHilbertSymbol_def, f, map_mul] using
    TauCeti.hilbertSymbol_mul_left (two_ne_zero_completion P h2) (f c) (f a) (f b)

/-- Right multiplicativity `(a, b * c)_P = (a, b)_P * (a, c)_P` of `placeHilbertSymbol`. -/
theorem placeHilbertSymbol_mul_right (P : Place k F) (a b c : Fˣ) :
    placeHilbertSymbol P a (b * c) = placeHilbertSymbol P a b * placeHilbertSymbol P a c := by
  simp only [placeHilbertSymbol_comm h2 P a, placeHilbertSymbol_mul_left hF h2 P]

/-- Left integer-power compatibility `(a ^ n, b)_P = (a, b)_P ^ n` of `placeHilbertSymbol`. -/
theorem placeHilbertSymbol_zpow_left (P : Place k F) (a b : Fˣ) (n : ℤ) :
    placeHilbertSymbol P (a ^ n) b = placeHilbertSymbol P a b ^ n := by
  have _ := isNonarchimedeanLocalField_completion hF P
  let f := Units.map (P.completionEmbedding : F →* P.Completion)
  simpa [placeHilbertSymbol_def, f, map_zpow] using
    TauCeti.hilbertSymbol_zpow_left (two_ne_zero_completion P h2) (f a) (f b) n

/-- Right integer-power compatibility `(a, b ^ n)_P = (a, b)_P ^ n` of `placeHilbertSymbol`. -/
theorem placeHilbertSymbol_zpow_right (P : Place k F) (a b : Fˣ) (n : ℤ) :
    placeHilbertSymbol P a (b ^ n) = placeHilbertSymbol P a b ^ n := by
  simp only [placeHilbertSymbol_comm h2 P a, placeHilbertSymbol_zpow_left hF h2 P]

/-- At any place `P` where both `a` and `b` have valuation `0`, the local Hilbert symbol is `1`. -/
theorem placeHilbertSymbol_eq_one_of_ord_eq_zero (P : Place k F) {a b : Fˣ}
    (ha : P.ord (a : F) = 0) (hb : P.ord (b : F) = 0) : placeHilbertSymbol P a b = 1 := by
  have _ := isNonarchimedeanLocalField_completion hF P
  obtain ⟨u, hu⟩ := mem_integer_of_ord_eq_zero P ha
  obtain ⟨v, hv⟩ := mem_integer_of_ord_eq_zero P hb
  rw [placeHilbertSymbol_def, ← hu, ← hv]
  exact TauCeti.hilbertSymbol_units_map_eq_one (isUnit_two_completionIntegers P h2) u v

/-- Over a global function field of odd characteristic, `(-1, -1)_P = 1` at every place `P`. -/
@[simp] theorem placeHilbertSymbol_neg_one_neg_one (P : Place k F) :
    placeHilbertSymbol P (-1) (-1) = 1 :=
  placeHilbertSymbol_eq_one_of_ord_eq_zero hF h2 P
    (by simp [Place.ord_neg]) (by simp [Place.ord_neg])

/-- For any `a, b ∈ Fˣ`, `placeHilbertSymbol P a b = 1` at all but finitely many places `P`. -/
theorem finite_mulSupport_placeHilbertSymbol (a b : Fˣ) :
    {P : Place k F | placeHilbertSymbol P a b ≠ 1}.Finite := by
  refine ((Place.finite_setOf_ord_ne_zero hF (a : F)).union
    (Place.finite_setOf_ord_ne_zero hF (b : F))).subset fun P hP ↦ ?_
  by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_ne_iff] at hnot
  exact hP (placeHilbertSymbol_eq_one_of_ord_eq_zero hF h2 P hnot.1 hnot.2)

end FiniteConst

end PlaceHilbertSymbol

section PlaceLocalHasse

variable {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
variable (hF : IsFunctionField k F) [Invertible (2 : F)]

/-- The local Hasse invariant at `P : Place k F` of an isometry class of regular quadratic forms
`c : RegularFormClass F`, evaluated via `TauCeti.RegularFormClass.localHasse`. -/
def placeLocalHasse (P : Place k F) (c : RegularFormClass F) : ℤˣ :=
  let _ := isNonarchimedeanLocalField_completion hF P
  let _ := invertibleOfNonzero (two_ne_zero_completion P (Invertible.ne_zero (2 : F)))
  RegularFormClass.localHasse (RegularFormClass.baseChange P.Completion c)

/-- Unfolding lemma for `placeLocalHasse`. -/
theorem placeLocalHasse_def (P : Place k F) (c : RegularFormClass F) :
    let _ := isNonarchimedeanLocalField_completion hF P
    let _ := invertibleOfNonzero (two_ne_zero_completion P (Invertible.ne_zero (2 : F)))
    placeLocalHasse hF P c =
      RegularFormClass.localHasse (RegularFormClass.baseChange P.Completion c) := by rfl

/-- On a diagonal presentation `⟨a₁, …, aₙ⟩`, `placeLocalHasse` is `∏_{i < j} (aᵢ, aⱼ)_P`. -/
@[simp] theorem placeLocalHasse_mk (P : Place k F) (p : RegularFormPresentation F) :
    placeLocalHasse hF P (Quotient.mk (regularFormSetoid F) p) =
      ∏ i, ∏ j ∈ Finset.Ioi i, placeHilbertSymbol P (p.2 i) (p.2 j) := by
  let _ := isNonarchimedeanLocalField_completion hF P
  let _ := invertibleOfNonzero (two_ne_zero_completion P (Invertible.ne_zero (2 : F)))
  have hp : RegularFormPresentation.baseChange P.Completion p =
      ⟨p.1, fun i ↦ Units.map (P.completionEmbedding : F →* P.Completion) (p.2 i)⟩ :=
    RegularFormPresentation.ext (RegularFormPresentation.fst_baseChange _ _) fun i ↦
      Units.ext (by simp [algebraMap_fieldCompletion_eq])
  rw [placeLocalHasse_def, RegularFormClass.baseChange_mk, hp, RegularFormClass.localHasse_mk]; rfl

@[simp] theorem placeLocalHasse_zero (P : Place k F) : placeLocalHasse hF P 0 = 1 := by
  let _ := isNonarchimedeanLocalField_completion hF P
  let _ := invertibleOfNonzero (two_ne_zero_completion P (Invertible.ne_zero (2 : F)))
  rw [placeLocalHasse_def, RegularFormClass.baseChange_zero, RegularFormClass.localHasse_zero]

@[simp] theorem placeLocalHasse_one (P : Place k F) : placeLocalHasse hF P 1 = 1 := by
  let _ := isNonarchimedeanLocalField_completion hF P
  let _ := invertibleOfNonzero (two_ne_zero_completion P (Invertible.ne_zero (2 : F)))
  exact RegularFormClass.localHasse_eq_one_of_rank_le_one (by simp)

/-- Every unary regular form `⟨a⟩` has trivial local Hasse invariant `s_P(⟨a⟩) = 1`. -/
theorem placeLocalHasse_mk_rankOne (P : Place k F) (a : Fˣ) :
    placeLocalHasse hF P (Quotient.mk (regularFormSetoid F) ⟨1, fun _ ↦ a⟩) = 1 := by
  rw [placeLocalHasse_mk]; exact Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j hj ↦
    (ne_of_lt (Finset.mem_Ioi.mp hj) (Subsingleton.elim i j)).elim

/-- Orthogonal-sum formula `s_P(c₁ ⊥ c₂) = s_P(c₁) · s_P(c₂) · (d(c₁), d(c₂))_P`. -/
theorem placeLocalHasse_add (P : Place k F) (c₁ c₂ : RegularFormClass F) :
    let _ := isNonarchimedeanLocalField_completion hF P
    let _ := invertibleOfNonzero (two_ne_zero_completion P (Invertible.ne_zero (2 : F)))
    placeLocalHasse hF P (c₁ + c₂) = placeLocalHasse hF P c₁ * placeLocalHasse hF P c₂ *
      hilbertSymbolOnSquareClasses
        (RegularFormClass.discr (RegularFormClass.baseChange P.Completion c₁))
        (RegularFormClass.discr (RegularFormClass.baseChange P.Completion c₂)) := by
  let _ := isNonarchimedeanLocalField_completion hF P
  let _ := invertibleOfNonzero (two_ne_zero_completion P (Invertible.ne_zero (2 : F)))
  rw [placeLocalHasse_def, placeLocalHasse_def, placeLocalHasse_def,
    RegularFormClass.baseChange_add, RegularFormClass.localHasse_add]

/-- If every diagonal entry of `p` has valuation `0` at `P`, then `placeLocalHasse hF P ⟦p⟧ = 1`. -/
theorem placeLocalHasse_eq_one_of_forall_ord_eq_zero (P : Place k F)
    (p : RegularFormPresentation F) (hp : ∀ i, P.ord (p.2 i : F) = 0) :
    placeLocalHasse hF P (Quotient.mk (regularFormSetoid F) p) = 1 := by
  rw [placeLocalHasse_mk]; exact Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j _ ↦
    placeHilbertSymbol_eq_one_of_ord_eq_zero hF (Invertible.ne_zero (2 : F)) P (hp i) (hp j)

/-- For any `c : RegularFormClass F`, `placeLocalHasse hF P c = 1` at all but finitely many `P`. -/
theorem finite_mulSupport_placeLocalHasse (c : RegularFormClass F) :
    {P : Place k F | placeLocalHasse hF P c ≠ 1}.Finite := by
  induction c using Quotient.inductionOn with
  | h p =>
    refine (Set.finite_iUnion fun i : Fin p.1 ↦
      Place.finite_setOf_ord_ne_zero hF (p.2 i : F)).subset fun P hP ↦ ?_
    by_contra hnot; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at hnot
    exact hP (placeLocalHasse_eq_one_of_forall_ord_eq_zero hF P p hnot)

end PlaceLocalHasse

/-! ### 2. Cohomological injectivity and the cyclic Hasse norm theorem -/

section CohomologyType0

/-- **Injectivity of `H²(Gal(L/F), Lˣ) → H²(Gal(L/F), I_L)`** on every normal layer of a global
function field, from exactness of `ffIdeleShortComplex` and vanishing of `H¹(Gal(L/F), C_L)`. -/
theorem ffMultiplicativeToIdeleH2_injective {Fq K : Type} [Field Fq] [Finite Fq] [Field K]
    [Algebra Fq K] [Algebra Fq (SeparableClosure K)] [IsScalarTower Fq K (SeparableClosure K)]
    (hK : IsFunctionField Fq K) (L : NormalLayer (AbsoluteGaloisGroup K)) :
    Function.Injective (ffMultiplicativeToIdeleH2 hK L) := by
  let S := groupCohomology.mapShortComplex₁ (ffIdeleShortComplex_shortExact hK L) (i := 1) rfl
  have _ : Subsingleton S.X₁ := subsingleton_h1_ffGlobalFormation hK L
  have hex := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1
    (groupCohomology.mapShortComplex₁_exact (ffIdeleShortComplex_shortExact hK L) (i := 1) rfl)
  refine (injective_iff_map_eq_zero _).2 fun y hy ↦ ?_
  rw [ffMultiplicativeToIdeleH2_def] at hy
  have hyker : y ∈ LinearMap.ker S.g.hom := hy
  rw [← hex] at hyker; obtain ⟨c, hc⟩ := hyker
  rw [← hc, Subsingleton.elim c 0, map_zero]; rfl

section IdelesRep

variable {k F L : Type} [Field k] [Field F] [Field L]
  [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L]

@[instance_reducible]
private def ffIdeleMulDistribMulAction :
    MulDistribMulAction (L ≃ₐ[F] L) (FunctionFieldIdeleGroup k L) :=
  MulDistribMulAction.compHom (FunctionFieldIdeleGroup k L) (ffIdeleGaloisAction k F L)

private abbrev ffIdelesRep : Rep ℤ (L ≃ₐ[F] L) :=
  let _ := ffIdeleMulDistribMulAction (k := k) (F := F) (L := L)
  Rep.ofMulDistribMulAction (L ≃ₐ[F] L) (FunctionFieldIdeleGroup k L)

private def ffUnitsToIdeles (hL : IsFunctionField k L) :
    Rep.ofMulDistribMulAction (L ≃ₐ[F] L) Lˣ ⟶ ffIdelesRep (k := k) (F := F) (L := L) :=
  let _ := ffIdeleMulDistribMulAction (k := k) (F := F) (L := L)
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (functionFieldPrincipalIdeleHom hL).toAdditive.toIntLinearMap fun σ a ↦
      congrArg Additive.ofMul (ffIdeleGaloisAction_principal hL σ a.toMul).symm

private def ffPrincipalIdeleShortComplex (hL : IsFunctionField k L) :
    ShortComplex (Rep ℤ (L ≃ₐ[F] L)) :=
  let _ := ffIdeleMulDistribMulAction (k := k) (F := F) (L := L)
  let _ := ffIdeleClassMulDistribMulAction (F := F) hL
  let toClass : ffIdelesRep (k := k) (F := F) (L := L) ⟶ ffIdeleClassRep (k := k) (F := F) hL :=
    Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
      (QuotientGroup.mk' (principalIdeleSubgroup hL)).toAdditive.toIntLinearMap fun σ x ↦
        congrArg Additive.ofMul (ffIdeleClass_smul_mk (F := F) hL σ x.toMul).symm
  ShortComplex.mk (ffUnitsToIdeles (k := k) (F := F) (L := L) hL) toClass <| by
    ext a; exact congrArg Additive.ofMul ((QuotientGroup.eq_one_iff _).2 ⟨a.toMul, rfl⟩)

private theorem ffPrincipalIdeleShortComplex_shortExact (hL : IsFunctionField k L) :
    (ffPrincipalIdeleShortComplex (k := k) (F := F) (L := L) hL).ShortExact where
  exact := (Rep.exact_iff_function_exact _).2 fun (_ : Additive (FunctionFieldIdeleGroup k L)) ↦
    ⟨fun hx ↦ let ⟨u, hu⟩ := (QuotientGroup.eq_one_iff _).1 (congrArg Additive.toMul hx)
      ⟨Additive.ofMul u, congrArg Additive.ofMul hu⟩,
     fun ⟨u, hu⟩ ↦ hu ▸ congrArg Additive.ofMul ((QuotientGroup.eq_one_iff _).2 ⟨u.toMul, rfl⟩)⟩
  mono_f := (Rep.mono_iff_injective _).2 fun _ _ hab ↦ Additive.toMul.injective <|
    functionFieldPrincipalIdeleHom_injective hL (congrArg Additive.toMul hab)
  epi_g := (Rep.epi_iff_surjective _).2 fun c ↦
    let ⟨x, hx⟩ := QuotientGroup.mk_surjective c.toMul
    ⟨Additive.ofMul x, congrArg Additive.ofMul hx⟩

private theorem cyclicHasseNorm_type0 [Finite k] [FiniteDimensional F L] [IsGalois F L]
    [IsCyclic (L ≃ₐ[F] L)] (hF : IsFunctionField k F) (a : Fˣ) :
    a ∈ (Algebra.normUnits F : Lˣ →* Fˣ).range ↔
      functionFieldPrincipalIdeleHom hF a ∈ (ffIdeleNorm k F L hF).toMonoidHom.range := by
  have hL : IsFunctionField k L := hF.finite_extension (E := L)
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨functionFieldPrincipalIdeleHom hL y,
      (ffIdeleNorm_principal k F L hF y).trans (congrArg _ hy)⟩, fun ⟨y, hy⟩ ↦ ?_⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := L ≃ₐ[F] L)
  have hg' (σ : L ≃ₐ[F] L) : σ ∈ Subgroup.zpowers g := Subgroup.mem_zpowers_iff.2 (hg σ)
  let _ : CommGroup (L ≃ₐ[F] L) := IsCyclic.commGroup
  let _ := ffIdeleMulDistribMulAction (k := k) (F := F) (L := L)
  let ρI := ffIdelesRep (k := k) (F := F) (L := L)
  have hfix : (Rep.toAdditive.symm (Additive.ofMul
      (ffIdeleExtension k F L (functionFieldPrincipalIdeleHom hF a))) : ρI) ∈
      LinearMap.ker (Rep.applyAsHom ρI g - 𝟙 _).hom.toLinearMap := by
    simp only [LinearMap.mem_ker, Rep.sub_hom, Representation.IntertwiningMap.sub_toLinearMap,
      LinearMap.sub_apply, sub_eq_zero]
    exact Rep.toAdditive.injective (Additive.toMul.injective
      (ffIdeleGaloisAction_ffIdeleExtension g (functionFieldPrincipalIdeleHom hF a)))
  have hnorm (z : ρI) : Rep.toAdditive (ρI.norm.asHom.hom z) =
      Additive.ofMul (ffIdeleExtension k F L (ffIdeleNorm k F L hF (Rep.toAdditive z).toMul)) := by
    apply Additive.toMul.injective; rw [ffIdeleExtension_ffIdeleNorm, Rep.norm_apply]
    exact (Representation.norm_ofMulDistribMulAction_eq (Rep.toAdditive z)).trans
      (Finset.prod_congr rfl fun _ _ ↦ rfl)
  have hmap0 : groupCohomology.map (MonoidHom.id _)
      (ffUnitsToIdeles (k := k) (F := F) (L := L) hL) 2 (cyclicClass hg' (Additive.ofMul a)) =
        0 := by
    have hkey : groupCohomology.map (MonoidHom.id _)
        (ffUnitsToIdeles (k := k) (F := F) (L := L) hL) 2 (cyclicClass hg' (Additive.ofMul a)) =
        Rep.FiniteCyclicGroup.groupCohomologyπEven ρI g hg' 2 even_two ⟨_, hfix⟩ := by
      rw [cyclicClass_apply]
      exact Rep.FiniteCyclicGroup.map_groupCohomologyπEven_two ρI g hg'
        (B := Rep.ofMulDistribMulAction (L ≃ₐ[F] L) Lˣ) (MonoidHom.id _) hg' 1 (pow_one g).symm
        (ffUnitsToIdeles (k := k) (F := F) (L := L) hL) 1 rfl _ _
        (Eq.trans (congrArg (fun x ↦ Rep.toAdditive.symm (Additive.ofMul x))
          (ffIdeleExtension_principal k F L hF a)) (one_smul ℤ _).symm)
    rw [hkey, Rep.FiniteCyclicGroup.groupCohomologyπEven_eq_zero_iff]
    exact ⟨Rep.toAdditive.symm (Additive.ofMul y), Rep.toAdditive.injective <|
      (hnorm _).trans (congrArg (Additive.ofMul ∘ ffIdeleExtension k F L) hy)⟩
  let hse := ffPrincipalIdeleShortComplex_shortExact (k := k) (F := F) (L := L) hL
  let S := groupCohomology.mapShortComplex₁ hse (i := 1) rfl
  have hex := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1
    (groupCohomology.mapShortComplex₁_exact hse (i := 1) rfl)
  have hker : cyclicClass hg' (Additive.ofMul a) ∈ LinearMap.ker S.g.hom := hmap0
  rw [← hex] at hker; obtain ⟨c, hc⟩ := hker
  have _ : Subsingleton S.X₁ := by
    let _ : Algebra k (SeparableClosure F) :=
      ((algebraMap F (SeparableClosure F)).comp (algebraMap k F)).toAlgebra
    have _ : IsScalarTower k F (SeparableClosure F) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    exact (subsingleton_groupCohomology_ffIdeleClassRep_iff_subsingleton_H hF 1).2
      (subsingleton_h1_ffGlobalFormation hF _)
  obtain ⟨z, hz⟩ := mem_normGroup_iff.1 ((cyclicClass_eq_zero_iff hg').1 (by
    rw [← hc, Subsingleton.elim c 0, map_zero]; rfl))
  exact ⟨z, Units.ext ((Algebra.coe_normUnits F z).trans hz)⟩

end IdelesRep

end CohomologyType0

section PlacewiseNorm

variable {k F L : Type*} [Field k] [Field F] [Field L]
  [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L] [FiniteDimensional F L]

private def completionCongrOverBase [IsGalois F L] {P : Place k F}
    {Q₁ Q₂ : Place k L} (hQ₁ : Q₁.restrict k F = P) (hQ₂ : Q₂.restrict k F = P)
    (σ : L ≃ₐ[F] L) (hσ : σ • Q₁ = Q₂) :
    let _ := P.completionExtensionAlgebra Q₁ hQ₁; let _ := P.completionExtensionAlgebra Q₂ hQ₂
    Q₁.Completion ≃ₐ[P.Completion] Q₂.Completion := by
  let _ := P.completionExtensionAlgebra Q₁ hQ₁; let _ := P.completionExtensionAlgebra Q₂ hQ₂
  have hv (x : L) : Q₂.valuation (σ.restrictScalars k x) = Q₁.valuation x := by
    rw [← hσ, AlgEquiv.coe_restrictScalars, Place.valuation_smul_apply]
  let f := Place.completionCongr Q₁ Q₂ (σ.restrictScalars k) hv
  refine AlgEquiv.ofRingEquiv (f := f.toRingEquiv) fun r ↦ ?_
  have heq : f.toRingHom.comp (P.completionExtension Q₁ hQ₁) = P.completionExtension Q₂ hQ₂ :=
    P.eq_completionExtension_of_continuous Q₂ hQ₂
      ((Place.continuous_completionCongr hv).comp (P.continuous_completionExtension Q₁ hQ₁))
      fun x ↦ by
        change f (P.completionExtension Q₁ hQ₁ (P.completionEmbedding x)) = _
        rw [P.completionExtension_completionEmbedding,
          Place.completionCongr_completionEmbedding, AlgEquiv.coe_restrictScalars, σ.commutes]
  rw [Place.algebraMap_completionExtensionAlgebra, Place.algebraMap_completionExtensionAlgebra]
  exact RingHom.congr_fun heq r

private theorem mem_range_baseChange_norm_iff_forall_place [IsGalois F L]
    (hF : IsFunctionField k F) (P : Place k F) (u : P.Completionˣ) :
    u ∈ (Algebra.normUnits P.Completion (S := P.Completion ⊗[F] L)).range ↔
      ∀ Q : Place k L, (hQ : Q.restrict k F = P) →
        let _ := P.completionExtensionAlgebra Q hQ
        u ∈ (Algebra.normUnits P.Completion (S := Q.Completion)).range := by
  classical
  let QType := {Q : Place k L // Q.restrict k F = P}
  let _ : Fintype QType := Fintype.ofFinite _
  let _ (Q : QType) : Algebra P.Completion Q.1.Completion := P.completionExtensionAlgebra Q.1 Q.2
  have _ (Q : QType) : FiniteDimensional P.Completion Q.1.Completion :=
    P.finiteDimensional_completion Q.1 Q.2
  let e := ffSemilocalEquiv (L := L) hF P
  have hle {Q₁ Q₂ : Place k L} (hQ₁ : Q₁.restrict k F = P) (hQ₂ : Q₂.restrict k F = P) :
      (let _ := P.completionExtensionAlgebra Q₁ hQ₁
       Algebra.normUnits P.Completion (S := Q₁.Completion)).range ≤
      (let _ := P.completionExtensionAlgebra Q₂ hQ₂
       Algebra.normUnits P.Completion (S := Q₂.Completion)).range := by
    obtain ⟨σ, hσ⟩ := Place.exists_smul_eq_of_restrict_eq (F := F) (k := k) (hQ₁.trans hQ₂.symm)
    let iso := completionCongrOverBase hQ₁ hQ₂ σ hσ
    let _ := P.completionExtensionAlgebra Q₁ hQ₁; let _ := P.completionExtensionAlgebra Q₂ hQ₂
    rintro _ ⟨z, rfl⟩
    exact ⟨Units.map iso.toRingEquiv.toRingHom.toMonoidHom z, Units.ext <| by
      simpa [Algebra.coe_normUnits] using Algebra.norm_eq_of_algEquiv iso (z : Q₁.Completion)⟩
  refine ⟨fun ⟨z, hz⟩ Q₀ hQ₀ ↦ ?_, fun hall ↦ ?_⟩
  · have hunit (Q : QType) : IsUnit ((e (z : P.Completion ⊗[F] L)) Q) :=
      (Pi.isUnit_iff.mp (z.isUnit.map e.toRingHom.toMonoidHom)) Q
    have hu_eq : u = ∏ Q : QType, Algebra.normUnits P.Completion (hunit Q).unit := Units.ext <| by
      rw [← hz, Algebra.coe_normUnits, ← Algebra.norm_eq_of_algEquiv e (z : P.Completion ⊗[F] L),
        Algebra.norm_pi, Units.coe_prod]
      exact Finset.prod_congr rfl fun Q _ ↦ by simp [Algebra.coe_normUnits]
    rw [hu_eq]; let _ := P.completionExtensionAlgebra Q₀ hQ₀
    exact Subgroup.prod_mem _ fun Q _ ↦ hle Q.2 hQ₀ ⟨(hunit Q).unit, rfl⟩
  · obtain ⟨Q₀, hQ₀⟩ :=
      Place.restrict_surjective_of_finiteDimensional (k' := k) hF (hF.finite_extension (E := L)) P
    let _ := P.completionExtensionAlgebra Q₀ hQ₀; obtain ⟨z₀, hz₀⟩ := hall Q₀ hQ₀
    let v (Q : QType) : Q.1.Completionˣ := if h : Q = ⟨Q₀, hQ₀⟩ then h ▸ z₀ else 1
    let y : ((Q : QType) → Q.1.Completion)ˣ := Units.mkOfMulEqOne
      (fun Q ↦ (v Q : Q.1.Completion)) (fun Q ↦ ((v Q)⁻¹ : Q.1.Completionˣ))
      (funext fun Q ↦ Units.mul_inv (v Q))
    refine ⟨Units.map e.symm.toRingHom.toMonoidHom y, Units.ext ?_⟩
    rw [Algebra.coe_normUnits]
    change Algebra.norm P.Completion (e.symm (y : _)) = (u : P.Completion)
    rw [Algebra.norm_eq_of_algEquiv e.symm (y : _), Algebra.norm_pi,
      Finset.prod_eq_single ⟨Q₀, hQ₀⟩]
    · rw [show (y : (Q : QType) → Q.1.Completion) ⟨Q₀, hQ₀⟩ = (z₀ : Q₀.Completion) by simp [y, v]]
      simpa [Algebra.coe_normUnits] using congrArg Units.val hz₀
    · intro Q _ hne; rw [show (y : (Q : QType) → Q.1.Completion) Q = 1 by simp [y, v, hne], map_one]
    · exact fun hnot ↦ (hnot (Finset.mem_univ _)).elim

private theorem mem_range_ffIdeleNorm_of_forall_ramified_finset [Finite k] [Algebra.IsSeparable F L]
    (hF : IsFunctionField k F) (x : FunctionFieldIdeleGroup k F)
    (hloc : ∀ P : Place k F, ∀ Q : Place k L, (hQ : Q.restrict k F = P) →
      let _ := P.completionExtensionAlgebra Q hQ
      ideleCoordUnit P x ∈ (Algebra.normUnits P.Completion (S := Q.Completion)).range) :
    x ∈ (ffIdeleNorm k F L hF).toMonoidHom.range := by
  classical
  choose qP hqP using fun P : Place k F ↦
    Place.restrict_surjective_of_finiteDimensional (k' := k) hF (hF.finite_extension (E := L)) P
  have hfinS : (((fun Q : Place k L ↦ Q.restrict k F) ''
      {Q : Place k L | Place.ramificationIdx F Q ≠ 1}) ∪
      {P : Place k F | P.completionPlace.ord (x.val P) ≠ 0}).Finite :=
    ((Place.finite_setOf_ramificationIdx_ne_one (k := k) (k' := k) (F := F) (F' := L) hF).image
      _).union (hasFiniteSupport_completionOrd x)
  exact mem_range_ffIdeleNorm_of_local_norms hF (S := hfinS.toFinset) (fun P ↦ ⟨qP P, hqP P⟩)
    (fun Q hQ ↦ by by_contra hne; exact hQ (hfinS.mem_toFinset.2 (Or.inl ⟨Q, hne, rfl⟩)))
    (fun P _ ↦ hloc P (qP P) (hqP P))
    (fun P hP ↦ by by_contra hne; exact hP (hfinS.mem_toFinset.2 (Or.inr hne)))

/-- For any finite Galois extension `L / F` of global function fields (arbitrary universes),
the principal idele of `a ∈ Fˣ` is an idele norm iff `a` is a local norm at every `Q ∣ P`. -/
theorem principalIdele_mem_range_ffIdeleNorm_iff_forall_place_norm [Finite k] [IsGalois F L]
    (hF : IsFunctionField k F) (a : Fˣ) :
    functionFieldPrincipalIdeleHom hF a ∈ (ffIdeleNorm k F L hF).toMonoidHom.range ↔
      ∀ P : Place k F, ∀ Q : Place k L, (hQ : Q.restrict k F = P) →
        let _ := P.completionExtensionAlgebra Q hQ
        Units.map (P.completionEmbedding : F →* P.Completion) a ∈
          (Algebra.normUnits P.Completion (S := Q.Completion)).range := by
  classical
  refine ⟨fun ⟨y, hy⟩ P Q₀ hQ₀ ↦ ?_, fun hall ↦
    mem_range_ffIdeleNorm_of_forall_ramified_finset hF _ fun P Q hQ ↦
      let ⟨u, hu⟩ := hall P Q hQ; ⟨u, hu.trans (Units.ext (by simp [ideleCoordUnit_val]))⟩⟩
  have hP : P.completionEmbedding (a : F) = ∏ᶠ Q : {Q : Place k L // Q.restrict k F = P},
      (let _ := P.completionExtensionAlgebra Q.1 Q.2; Algebra.norm P.Completion (y.val Q.1)) := by
    simpa [coe_ffIdeleNorm, ffAdeleNorm_apply] using
      (congrArg (fun z : FunctionFieldIdeleGroup k F ↦ z.val P) hy).symm
  let QType := {Q : Place k L // Q.restrict k F = P}
  let _ : Fintype QType := Fintype.ofFinite _
  let _ (Q : QType) : Algebra P.Completion Q.1.Completion := P.completionExtensionAlgebra Q.1 Q.2
  have _ (Q : QType) : FiniteDimensional P.Completion Q.1.Completion :=
    P.finiteDimensional_completion Q.1 Q.2
  let e := ffSemilocalEquiv (L := L) hF P
  let w : ((Q : QType) → Q.1.Completion)ˣ := Units.mkOfMulEqOne (fun Q ↦ y.val Q.1)
    (fun Q ↦ y.inv Q.1)
    (funext fun Q ↦ congrArg (fun z : FunctionFieldAdeleRing k L ↦ z Q.1) y.mul_inv)
  refine (mem_range_baseChange_norm_iff_forall_place hF P _).1
    ⟨Units.map e.symm.toRingHom.toMonoidHom w, Units.ext ?_⟩ Q₀ hQ₀
  rw [Algebra.coe_normUnits]
  change Algebra.norm P.Completion (e.symm (w : _)) = P.completionEmbedding (a : F)
  rw [Algebra.norm_eq_of_algEquiv e.symm (w : _), Algebra.norm_pi, hP, finprod_eq_prod_of_fintype]
  rfl

/-- Placewise semilocal characterization of idele norms for a finite Galois extension `L / F`
(arbitrary universes). -/
theorem principalIdele_mem_range_ffIdeleNorm_iff_forall_baseChange_norm [Finite k] [IsGalois F L]
    (hF : IsFunctionField k F) (a : Fˣ) :
    functionFieldPrincipalIdeleHom hF a ∈ (ffIdeleNorm k F L hF).toMonoidHom.range ↔
      ∀ P : Place k F,
        Units.map (P.completionEmbedding : F →* P.Completion) a ∈
          (Algebra.normUnits P.Completion (S := P.Completion ⊗[F] L)).range :=
  (principalIdele_mem_range_ffIdeleNorm_iff_forall_place_norm hF a).trans
    (forall_congr' fun P ↦ (mem_range_baseChange_norm_iff_forall_place hF P _).symm)

end PlacewiseNorm

/-! ### 2B. Universe lifting (`Shrink.{0}`) and cyclic Hasse norm theorem -/

section UniverseLift

private theorem countable_of_isFunctionField {k : Type u} [Field k] [Finite k]
    {F : Type v} [Field F] [Algebra k F] (hF : IsFunctionField k F) : Countable F := by
  obtain ⟨x, hx⟩ := hF.exists_transcendental
  have _ : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin hx
  have _ : Countable k[X] := AddMonoidAlgebra.coeff_injective.countable
  let S : IntermediateField k F :=
    { carrier := {z | ∃ p q : k[X], aeval x q ≠ 0 ∧ z = aeval x p / aeval x q}
      mul_mem' := by rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩; exact
        ⟨p₁ * p₂, q₁ * q₂, by simp [hq₁, hq₂], by rw [map_mul, map_mul, div_mul_div_comm]⟩
      add_mem' := by rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩; exact
        ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, by simp [hq₁, hq₂], by
          rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hq₁ hq₂, mul_comm (aeval x q₁)]⟩
      algebraMap_mem' := fun c ↦ ⟨C c, 1, by simp, by simp⟩
      inv_mem' := by rintro _ ⟨p, q, hq, rfl⟩; by_cases hp : aeval x p = 0
                     · exact ⟨0, 1, by simp, by simp [hp]⟩
                     · exact ⟨q, p, hp, by rw [inv_div]⟩ }
  have _ : Countable S := (show Function.Surjective
      (fun pq : {pq : k[X] × k[X] // aeval x pq.2 ≠ 0} ↦
        (⟨aeval x pq.1.1 / aeval x pq.1.2, ⟨pq.1.1, pq.1.2, pq.2, rfl⟩⟩ : S)) from
      fun ⟨_, p, q, hq, h⟩ ↦ ⟨⟨(p, q), hq⟩, Subtype.ext h.symm⟩).countable
  have _ : Countable k⟮x⟯ := (IntermediateField.inclusion (IntermediateField.adjoin_simple_le_iff.2
      ⟨X, 1, by simp, by simp⟩ : k⟮x⟯ ≤ S)).injective.countable
  exact (Equiv.countable_iff (Module.finBasis k⟮x⟯ F).equivFun.toEquiv).2 inferInstance

private theorem exists_ringEquiv_type0 (R : Type*) [Field R] [Small.{0} R] :
    ∃ (R₀ : Type) (_ : Field R₀), Nonempty (R ≃+* R₀) := by
  let e := equivShrink R; let _ : Field (Shrink.{0} R) := e.symm.field
  exact ⟨Shrink.{0} R, inferInstance, ⟨⟨e,
    fun x y ↦ by change e (x * y) = e (e.symm (e x) * e.symm (e y)); simp,
    fun x y ↦ by change e (x + y) = e (e.symm (e x) + e.symm (e y)); simp⟩⟩⟩

section RingEquivHelpers

variable {A₁ A₂ B₁ B₂ : Type*} [Field A₁] [Field A₂] [Field B₁] [Field B₂]
  [Algebra A₁ B₁] [Algebra A₂ B₂] (eA : A₁ ≃+* A₂) (eB : B₁ ≃+* B₂)
  (hAB : ∀ a, eB (algebraMap A₁ B₁ a) = algebraMap A₂ B₂ (eA a))
include eA eB hAB

private theorem finiteDimensional_of_ringEquiv [FiniteDimensional A₁ B₁] :
    FiniteDimensional A₂ B₂ := by
  classical
  obtain ⟨s, hs⟩ := (inferInstance : Module.Finite A₁ B₁).fg_top
  refine Module.Finite.of_fg_top ⟨s.image eB, eq_top_iff.2 fun y _ ↦ ?_⟩
  simpa using Submodule.span_induction
    (p := fun z _ ↦ eB z ∈ Submodule.span A₂ (s.image eB : Set B₂))
    (fun x hx ↦ Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem eB hx))) (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
    (fun a x _ hx ↦ by
      rw [Algebra.smul_def, map_mul, hAB, ← Algebra.smul_def]; exact Submodule.smul_mem _ _ hx)
    (hs ▸ Submodule.mem_top : eB.symm y ∈ Submodule.span A₁ (s : Set B₁))

private theorem mem_adjoin_of_ringEquiv (t : B₁) (z : A₁⟮t⟯) : eB z ∈ A₂⟮eB t⟯ := by
  let S : IntermediateField A₁ B₁ :=
    { carrier := {z | eB z ∈ A₂⟮eB t⟯}
      mul_mem' := fun ha hb ↦ by rw [Set.mem_ofPred_eq, map_mul]; exact A₂⟮eB t⟯.mul_mem ha hb
      add_mem' := fun ha hb ↦ by rw [Set.mem_ofPred_eq, map_add]; exact A₂⟮eB t⟯.add_mem ha hb
      algebraMap_mem' := fun c ↦ by rw [Set.mem_ofPred_eq, hAB]; exact A₂⟮eB t⟯.algebraMap_mem _
      inv_mem' := fun {_} ha ↦ by rw [Set.mem_ofPred_eq, map_inv₀]; exact A₂⟮eB t⟯.inv_mem ha }
  exact (IntermediateField.adjoin_simple_le_iff.2
    (IntermediateField.mem_adjoin_simple_self A₂ (eB t)) : A₁⟮t⟯ ≤ S) z.2

private theorem isFunctionField_of_ringEquiv (hF₁ : IsFunctionField A₁ B₁) :
    IsFunctionField A₂ B₂ := by
  obtain ⟨x, hx⟩ := hF₁.exists_transcendental
  have _ : FiniteDimensional A₁⟮x⟯ B₁ := hF₁.finiteDimensional_adjoin hx
  have hsymm (c : A₂) : eB.symm (algebraMap A₂ B₂ c) = algebraMap A₁ B₁ (eA.symm c) :=
    eB.injective (by simp [hAB])
  have hx₂ : Transcendental A₂ (eB x) := fun ⟨p, hp0, hpeval⟩ ↦
    hx ⟨p.map eA.symm.toRingHom,
      fun h0 ↦ hp0 ((Polynomial.map_eq_zero_iff eA.symm.injective).1 h0), by
      have h1 : eB.symm (aeval (eB x) p) = aeval x (p.map eA.symm.toRingHom) := by
        rw [aeval_def, aeval_def, eval₂_map]
        change eB.symm.toRingHom (eval₂ (algebraMap A₂ B₂) (eB x) p) = _
        rw [hom_eval₂]; exact congrArg₂ (eval₂ · · p) (RingHom.ext hsymm) (eB.symm_apply_apply x)
      rw [hpeval, map_zero] at h1; exact h1.symm⟩
  let eAdj : A₁⟮x⟯ ≃+* A₂⟮eB x⟯ :=
    { toFun := fun z ↦ ⟨eB z, mem_adjoin_of_ringEquiv eA eB hAB x z⟩
      invFun := fun z ↦ ⟨eB.symm z, by
        simpa [eB.symm_apply_apply] using mem_adjoin_of_ringEquiv eA.symm eB.symm hsymm (eB x) z⟩
      left_inv := fun z ↦ Subtype.ext (eB.symm_apply_apply z)
      right_inv := fun z ↦ Subtype.ext (eB.apply_symm_apply z)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul eB _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add eB _ _) }
  have _ := finiteDimensional_of_ringEquiv eAdj eB (fun _ ↦ rfl)
  exact IsFunctionField.of_finiteDimensional_adjoin hx₂

private def galMulEquivOfRingEquiv : (B₁ ≃ₐ[A₁] B₁) ≃* (B₂ ≃ₐ[A₂] B₂) where
  toFun σ := AlgEquiv.ofRingEquiv (f := eB.symm.trans (σ.toRingEquiv.trans eB)) fun x ↦ by
    change eB (σ (eB.symm (algebraMap A₂ B₂ x))) = algebraMap A₂ B₂ x
    rw [show eB.symm (algebraMap A₂ B₂ x) = algebraMap A₁ B₁ (eA.symm x) from
      eB.injective (by simp [hAB]), σ.commutes, hAB, eA.apply_symm_apply]
  invFun τ := AlgEquiv.ofRingEquiv (f := eB.trans (τ.toRingEquiv.trans eB.symm)) fun x ↦ by
    change eB.symm (τ (eB (algebraMap A₁ B₁ x))) = algebraMap A₁ B₁ x
    rw [hAB, τ.commutes]; exact eB.injective (by simp [hAB])
  left_inv _ := AlgEquiv.ext fun _ ↦ by simp
  right_inv _ := AlgEquiv.ext fun _ ↦ by simp
  map_mul' _ _ := AlgEquiv.ext fun _ ↦ by simp

private theorem isGalois_of_ringEquiv [FiniteDimensional A₁ B₁] [IsGalois A₁ B₁] :
    IsGalois A₂ B₂ := by
  have _ := finiteDimensional_of_ringEquiv eA eB hAB
  refine IsGalois.of_fixedField_eq_bot A₂ B₂
    (eq_bot_iff.2 fun y hy ↦ IntermediateField.mem_bot.2 ?_)
  have hmem : eB.symm y ∈ (⊥ : IntermediateField A₁ B₁) :=
    (IsGalois.mem_bot_iff_fixed (eB.symm y)).2 fun σ ↦ by
      simpa [galMulEquivOfRingEquiv] using congrArg eB.symm
        ((IntermediateField.mem_fixedField_iff _ _).1 hy
          (galMulEquivOfRingEquiv eA eB hAB σ) (Subgroup.mem_top _))
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 hmem
  exact ⟨eA a, by rw [← hAB, ha, eB.apply_symm_apply]⟩

private theorem mem_range_normUnits_iff_of_ringEquiv [FiniteDimensional A₁ B₁] [IsGalois A₁ B₁]
    [FiniteDimensional A₂ B₂] [IsGalois A₂ B₂] (a : A₁ˣ) :
    a ∈ (Algebra.normUnits A₁ : B₁ˣ →* A₁ˣ).range ↔
      Units.map (eA : A₁ →* A₂) a ∈ (Algebra.normUnits A₂ : B₂ˣ →* A₂ˣ).range := by
  have hnorm (y : B₁) : eA (Algebra.norm A₁ y) = Algebra.norm A₂ (eB y) := by
    apply (algebraMap A₂ B₂).injective
    rw [← hAB, Algebra.norm_eq_prod_automorphisms, Algebra.norm_eq_prod_automorphisms, map_prod]
    exact Fintype.prod_equiv (galMulEquivOfRingEquiv eA eB hAB).toEquiv _ _ fun σ ↦ by
      change eB (σ y) = eB (σ (eB.symm (eB y))); simp
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨Units.map (eB : B₁ →* B₂) y, Units.ext ?_⟩,
    fun ⟨y₀, hy₀⟩ ↦ ⟨Units.map (eB.symm : B₂ →* B₁) y₀, Units.ext ?_⟩⟩
  · simpa [Algebra.coe_normUnits, hnorm] using congrArg (fun z : A₁ˣ ↦ eA (z : A₁)) hy
  · apply eA.injective; have h1 := hnorm (eB.symm (y₀ : B₂)); rw [eB.apply_symm_apply] at h1
    simpa [Algebra.coe_normUnits, h1] using congrArg Units.val hy₀

private def completionEquivOfRingEquiv (P : Place A₁ B₁) :
    P.Completion ≃+* (Place.equivOfRingEquiv eA eB hAB P).Completion :=
  Valuation.Completion.congr eB (fun x ↦ by simp [Place.valuation_equivOfRingEquiv])

private theorem completionEquivOfRingEquiv_embedding (P : Place A₁ B₁) (x : B₁) :
    completionEquivOfRingEquiv eA eB hAB P (P.completionEmbedding x) =
      (Place.equivOfRingEquiv eA eB hAB P).completionEmbedding (eB x) := by
  rw [Place.completionEmbedding_apply, Place.completionEmbedding_apply, completionEquivOfRingEquiv]
  exact Valuation.Completion.congr_coe _ x

end RingEquivHelpers

private theorem exists_shrink_base {k : Type u} {F : Type v} [Field k] [Finite k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) :
    ∃ (k₀ F₀ : Type) (_ : Field k₀) (_ : Finite k₀) (_ : Field F₀) (_ : Algebra k₀ F₀)
      (eK : k ≃+* k₀) (eF : F ≃+* F₀),
      (∀ c, eF (algebraMap k F c) = algebraMap k₀ F₀ (eK c)) ∧ IsFunctionField k₀ F₀ := by
  have _ : Countable F := countable_of_isFunctionField hF
  have _ : Small.{0} k := Countable.toSmall k; have _ : Small.{0} F := Countable.toSmall F
  obtain ⟨k₀, _, ⟨eK⟩⟩ := exists_ringEquiv_type0 k; obtain ⟨F₀, _, ⟨eF⟩⟩ := exists_ringEquiv_type0 F
  have _ : Finite k₀ := Finite.of_equiv k eK.toEquiv
  let _ : Algebra k₀ F₀ := (eF.toRingHom.comp ((algebraMap k F).comp eK.symm.toRingHom)).toAlgebra
  have hKF (c : k) : eF (algebraMap k F c) = algebraMap k₀ F₀ (eK c) := by
    change eF (algebraMap k F c) = eF (algebraMap k F (eK.symm (eK c))); simp
  exact ⟨k₀, F₀, inferInstance, inferInstance, inferInstance, inferInstance, eK, eF, hKF,
    isFunctionField_of_ringEquiv eK eF hKF hF⟩

section CyclicNormTheorems

variable {k : Type u} {F : Type v} {L : Type w}
  [Field k] [Finite k] [Field F] [Field L]
  [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
  [FiniteDimensional F L] [IsGalois F L] [IsCyclic (L ≃ₐ[F] L)]

/-- **The Cyclic Hasse Norm Theorem** (arbitrary universes, idelic form): for any cyclic Galois
extension `L / F` of global function fields over a finite constant field `k`, `a ∈ Fˣ` is a global
norm from `Lˣ` iff its principal idele is an idele norm from `𝕀_L`. -/
theorem cyclicHasseNorm (hF : IsFunctionField k F) (a : Fˣ) :
    a ∈ (Algebra.normUnits F : Lˣ →* Fˣ).range ↔
      functionFieldPrincipalIdeleHom hF a ∈ (ffIdeleNorm k F L hF).toMonoidHom.range := by
  obtain ⟨k₀, F₀, _, _, _, _, eK, eF, hKF, hF₀⟩ := exists_shrink_base hF
  have _ : Countable L := countable_of_isFunctionField (hF.finite_extension (E := L))
  have _ : Small.{0} L := Countable.toSmall L; obtain ⟨L₀, _, ⟨eL⟩⟩ := exists_ringEquiv_type0 L
  let _ : Algebra k₀ L₀ := (eL.toRingHom.comp ((algebraMap k L).comp eK.symm.toRingHom)).toAlgebra
  let _ : Algebra F₀ L₀ := (eL.toRingHom.comp ((algebraMap F L).comp eF.symm.toRingHom)).toAlgebra
  have hKL (c : k) : eL (algebraMap k L c) = algebraMap k₀ L₀ (eK c) := by
    change eL (algebraMap k L c) = eL (algebraMap k L (eK.symm (eK c))); simp
  have hFL (x : F) : eL (algebraMap F L x) = algebraMap F₀ L₀ (eF x) := by
    change eL (algebraMap F L x) = eL (algebraMap F L (eF.symm (eF x))); simp
  have _ : IsScalarTower k₀ F₀ L₀ := IsScalarTower.of_algebraMap_eq fun c ↦ by
    obtain ⟨c, rfl⟩ := eK.surjective c
    rw [← hKF, ← hFL, ← hKL, IsScalarTower.algebraMap_apply k F L]
  have _ := finiteDimensional_of_ringEquiv eF eL hFL; have _ := isGalois_of_ringEquiv eF eL hFL
  have _ : IsCyclic (L₀ ≃ₐ[F₀] L₀) := (galMulEquivOfRingEquiv eF eL hFL).isCyclic.1 ‹_›
  let a₀ : F₀ˣ := Units.map (eF : F →* F₀) a
  let ePF := Place.equivOfRingEquiv eK eF hKF; let ePL := Place.equivOfRingEquiv eK eL hKL
  have hres_eq (Q : Place k L) : (ePL Q).restrict k₀ F₀ = ePF (Q.restrict k F) :=
    Place.restrict_equivOfRingEquiv eK eL hKL eF hFL hKF Q
  let LN (P : Place k F) (Q : Place k L) (hQ : Q.restrict k F = P) : Prop :=
    let _ := P.completionExtensionAlgebra Q hQ
    Units.map (P.completionEmbedding : F →* P.Completion) a ∈
      (Algebra.normUnits P.Completion (S := Q.Completion)).range
  let LN₀ (P₀ : Place k₀ F₀) (Q₀ : Place k₀ L₀) (hQ₀ : Q₀.restrict k₀ F₀ = P₀) : Prop :=
    let _ := P₀.completionExtensionAlgebra Q₀ hQ₀
    Units.map (P₀.completionEmbedding : F₀ →* P₀.Completion) a₀ ∈
      (Algebra.normUnits P₀.Completion (S := Q₀.Completion)).range
  have hpair (P : Place k F) (Q : Place k L) (hQ : Q.restrict k F = P) :
      LN P Q hQ ↔ LN₀ (ePF P) (ePL Q) (by rw [hres_eq, hQ]) := by
    let hQ₀ : (ePL Q).restrict k₀ F₀ = ePF P := by rw [hres_eq, hQ]
    let _ := P.completionExtensionAlgebra Q hQ; let _ := (ePF P).completionExtensionAlgebra _ hQ₀
    have _ := P.finiteDimensional_completion Q hQ
    have _ := (ePF P).finiteDimensional_completion (ePL Q) hQ₀
    have _ := isGalois_completion P Q hQ; have _ := isGalois_completion (ePF P) (ePL Q) hQ₀
    let eP := completionEquivOfRingEquiv eK eF hKF P
    let eQ := completionEquivOfRingEquiv eK eL hKL Q
    have hcommPQ (x : P.Completion) : eQ (algebraMap P.Completion Q.Completion x) =
        algebraMap (ePF P).Completion (ePL Q).Completion (eP x) := by
      rw [Place.algebraMap_completionExtensionAlgebra, Place.algebraMap_completionExtensionAlgebra]
      refine congrFun (P.denseRange_completionEmbedding.equalizer
        ((Valuation.Completion.continuous_congr _).comp (P.continuous_completionExtension Q hQ))
        (((ePF P).continuous_completionExtension (ePL Q) hQ₀).comp
          (Valuation.Completion.continuous_congr _)) (funext fun y ↦ ?_)) x
      change eQ (P.completionExtension Q hQ (P.completionEmbedding y)) =
        (ePF P).completionExtension (ePL Q) hQ₀ (eP (P.completionEmbedding y))
      rw [P.completionExtension_completionEmbedding, completionEquivOfRingEquiv_embedding,
        completionEquivOfRingEquiv_embedding, Place.completionExtension_completionEmbedding, hFL]
    have ha_eq : Units.map (eP : P.Completion →* (ePF P).Completion)
        (Units.map (P.completionEmbedding : F →* P.Completion) a) =
        Units.map ((ePF P).completionEmbedding : F₀ →* (ePF P).Completion) a₀ :=
      Units.ext (completionEquivOfRingEquiv_embedding eK eF hKF P a)
    simpa [LN, LN₀, ha_eq] using mem_range_normUnits_iff_of_ringEquiv eP eQ hcommPQ
      (Units.map (P.completionEmbedding : F →* P.Completion) a)
  have hloc : (∀ P Q hQ, LN P Q hQ) ↔ (∀ P₀ Q₀ hQ₀, LN₀ P₀ Q₀ hQ₀) :=
    ⟨fun h P₀ Q₀ hQ₀ ↦ by
      obtain ⟨Q, rfl⟩ := ePL.surjective Q₀
      obtain rfl : P₀ = ePF (Q.restrict k F) := hQ₀.symm.trans (hres_eq Q)
      exact (hpair (Q.restrict k F) Q rfl).1 (h (Q.restrict k F) Q rfl),
     fun h P Q hQ ↦ (hpair P Q hQ).2 (h (ePF P) (ePL Q) (by rw [hres_eq, hQ]))⟩
  rw [mem_range_normUnits_iff_of_ringEquiv eF eL hFL a, cyclicHasseNorm_type0 hF₀ a₀,
    principalIdele_mem_range_ffIdeleNorm_iff_forall_place_norm hF₀ a₀,
    principalIdele_mem_range_ffIdeleNorm_iff_forall_place_norm hF a]
  exact hloc.symm

/-- **The Cyclic Hasse Norm Theorem** (semilocal base-change form, arbitrary universes). -/
theorem isGlobalNorm_iff_forall_baseChange_norm (hF : IsFunctionField k F) (a : Fˣ) :
    a ∈ (Algebra.normUnits F : Lˣ →* Fˣ).range ↔
      ∀ P : Place k F,
        Units.map (P.completionEmbedding : F →* P.Completion) a ∈
          (Algebra.normUnits P.Completion (S := P.Completion ⊗[F] L)).range :=
  (cyclicHasseNorm hF a).trans
    (principalIdele_mem_range_ffIdeleNorm_iff_forall_baseChange_norm hF a)

/-- **The Cyclic Hasse Norm Theorem** (placewise completion form, arbitrary universes). -/
theorem isGlobalNorm_iff_forall_place_norm (hF : IsFunctionField k F) (a : Fˣ) :
    a ∈ (Algebra.normUnits F : Lˣ →* Fˣ).range ↔
      ∀ P : Place k F, ∀ Q : Place k L, (hQ : Q.restrict k F = P) →
        let _ := P.completionExtensionAlgebra Q hQ
        Units.map (P.completionEmbedding : F →* P.Completion) a ∈
          (Algebra.normUnits P.Completion (S := Q.Completion)).range :=
  (cyclicHasseNorm hF a).trans
    (principalIdele_mem_range_ffIdeleNorm_iff_forall_place_norm hF a)

end CyclicNormTheorems

end UniverseLift

/-! ### 3. Global square theorem and quadratic norm local-global principle -/

section GlobalSquareAndQuadratic

private theorem isGalois_quadraticAlgebra {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {d : F}
    (hd : ¬ IsSquare d) :
    let _ : Fact (¬ IsSquare d) := ⟨hd⟩; IsGalois F (QuadraticAlgebra F d 0) := by
  let _ : Fact (¬ IsSquare d) := ⟨hd⟩
  have _ : Algebra.IsQuadraticExtension F (QuadraticAlgebra F d 0) :=
    ⟨QuadraticAlgebra.finrank_eq_two d 0⟩
  have hσ : (QuadraticAlgebra.starAlgEquiv : QuadraticAlgebra F d 0 ≃ₐ[F] _) ≠ 1 := fun h ↦ h2 <| by
    have hω := congrArg QuadraticAlgebra.im (DFunLike.congr_fun h QuadraticAlgebra.omega)
    change (-1 : F) = 1 at hω; linear_combination -hω
  exact Algebra.IsQuadraticExtension.isGalois_of_algEquiv_ne_one F (QuadraticAlgebra F d 0) hσ

private theorem isCyclic_quadraticAlgebra {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {d : F}
    (hd : ¬ IsSquare d) :
    let _ : Fact (¬ IsSquare d) := ⟨hd⟩
    IsCyclic (QuadraticAlgebra F d 0 ≃ₐ[F] QuadraticAlgebra F d 0) := by
  let _ : Fact (¬ IsSquare d) := ⟨hd⟩; have _ := isGalois_quadraticAlgebra h2 hd
  exact isCyclic_of_prime_card (p := 2) (by
    rw [IsGalois.card_aut_eq_finrank, QuadraticAlgebra.finrank_eq_two])

private theorem isSquare_iff_forall_place_completion_type0 {k F : Type} [Field k] [Finite k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (h2 : (2 : F) ≠ 0) (a : F) :
    IsSquare a ↔ ∀ P : Place k F, IsSquare (P.completionEmbedding a) := by
  refine ⟨fun ⟨r, hr⟩ P ↦ ⟨P.completionEmbedding r, by rw [← map_mul, ← hr]⟩, fun hloc ↦ ?_⟩
  by_contra hns; let _ : Fact (¬ IsSquare a) := ⟨hns⟩; let L := QuadraticAlgebra F a 0
  have _ := isGalois_quadraticAlgebra h2 hns; have _ := isCyclic_quadraticAlgebra h2 hns
  have hsurj_ext (P : Place k F) (Q : Place k L) (hQ : Q.restrict k F = P) :
      Function.Surjective (P.completionExtension Q hQ) := by
    classical
    intro z; obtain ⟨r, hr⟩ := hloc P
    have hωsq : (Q.completionEmbedding QuadraticAlgebra.omega) ^ 2 =
        (P.completionExtension Q hQ r) ^ 2 := by
      rw [← map_pow, QuadraticAlgebra.omega_pow_two_eq_add, zero_smul, add_zero,
        ← Algebra.algebraMap_eq_smul_one, ← P.completionExtension_completionEmbedding Q hQ a,
        hr, map_mul, pow_two]
    obtain ⟨r₀, hr₀⟩ : ∃ r₀, P.completionExtension Q hQ r₀ =
        Q.completionEmbedding QuadraticAlgebra.omega := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hωsq with h | h
      · exact ⟨r, h.symm⟩
      · exact ⟨-r, by rw [map_neg, ← h]⟩
    let QType := {Q' : Place k L // Q'.restrict k F = P}
    let _ (Q' : QType) : Algebra P.Completion Q'.1.Completion :=
      P.completionExtensionAlgebra Q'.1 Q'.2
    let e := ffSemilocalEquiv (L := L) hF P
    let target (Q' : QType) : Q'.1.Completion := if h : Q' = ⟨Q, hQ⟩ then h ▸ z else 0
    have hmem_range (t : P.Completion ⊗[F] L) :
        e t ⟨Q, hQ⟩ ∈ Set.range (P.completionExtension Q hQ) := by
      refine TensorProduct.inductionOn t (fun c x ↦ ?_) (fun _ _ ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ↦
        ⟨u₁ + u₂, by rw [map_add, map_add, Pi.add_apply, hu₁, hu₂]⟩)
      rw [ffSemilocalEquiv_tmul]
      have hx : x = algebraMap F L x.re + algebraMap F L x.im * QuadraticAlgebra.omega := by
        conv_lhs => rw [← QuadraticAlgebra.re_smul_add_im_smul x]
        rw [Algebra.smul_def, Algebra.smul_def, mul_one]
      rw [hx, map_add, map_mul, ← P.completionExtension_completionEmbedding Q hQ x.re,
        ← P.completionExtension_completionEmbedding Q hQ x.im, ← hr₀]
      exact ⟨c * (P.completionEmbedding x.re + P.completionEmbedding x.im * r₀),
        by simp [map_mul, map_add]⟩
    have hz_eq : e (e.symm target) ⟨Q, hQ⟩ = z := by
      rw [e.apply_symm_apply]; change target ⟨Q, hQ⟩ = z; simp [target]
    simpa [hz_eq] using hmem_range (e.symm target)
  have hnorm_surj : Function.Surjective (ffIdeleNorm k F L hF) := fun x ↦
    mem_range_ffIdeleNorm_of_forall_ramified_finset hF x fun P Q hQ ↦ by
      let _ := P.completionExtensionAlgebra Q hQ; have _ := P.finiteDimensional_completion Q hQ
      let iso := AlgEquiv.ofBijective (Algebra.ofId P.Completion Q.Completion) (by
        change Function.Bijective (algebraMap P.Completion Q.Completion)
        rw [Place.algebraMap_completionExtensionAlgebra]
        exact ⟨(P.completionExtension Q hQ).injective, hsurj_ext P Q hQ⟩)
      refine ⟨Units.map iso.toRingHom.toMonoidHom (ideleCoordUnit P x), Units.ext ?_⟩
      rw [Algebra.coe_normUnits]
      change Algebra.norm P.Completion (iso (ideleCoordUnit P x : P.Completion)) = _
      rw [Algebra.norm_eq_of_algEquiv iso, Algebra.norm_self]; rfl
  have hdeg1 : Module.finrank F (QuadraticAlgebra F a 0) = 1 :=
    finrank_eq_one_of_surjective_ffIdeleClassNorm hF L fun c ↦ by
      induction c using QuotientGroup.induction_on with
      | H x => obtain ⟨y, hy⟩ := hnorm_surj x; exact ⟨_, by rw [ffIdeleClassNorm_mk, hy]⟩
  have hdeg2 := QuadraticAlgebra.finrank_eq_two a (0 : F); omega

section GlobalSquareTheorems

variable {k : Type u} {F : Type v} [Field k] [hfin : Finite k] [Field F] [Algebra k F]
  (hF : IsFunctionField k F) (h2 : (2 : F) ≠ 0)
include hfin hF h2

/-- **Global Square Theorem** (arbitrary universes): in a global function field of odd
characteristic, `a : F` is a square iff it is a square in every completion `P.Completion`. -/
theorem isSquare_iff_forall_place_completion (a : F) :
    IsSquare a ↔ ∀ P : Place k F, IsSquare (P.completionEmbedding a) := by
  obtain ⟨k₀, F₀, _, _, _, _, eK, eF, hKF, hF₀⟩ := exists_shrink_base hF
  have h2₀ : (2 : F₀) ≠ 0 := fun h ↦ h2 (eF.injective (by rw [map_ofNat, map_zero]; exact h))
  let eP := Place.equivOfRingEquiv eK eF hKF
  have hsq : IsSquare a ↔ IsSquare (eF a) :=
    ⟨fun ⟨r, hr⟩ ↦ ⟨eF r, by rw [← map_mul, ← hr]⟩,
     fun ⟨r, hr⟩ ↦ ⟨eF.symm r, eF.injective (by simp [hr])⟩⟩
  have hloc : (∀ P : Place k F, IsSquare (P.completionEmbedding a)) ↔
      (∀ P₀ : Place k₀ F₀, IsSquare (P₀.completionEmbedding (eF a))) :=
    ⟨fun h P₀ ↦ by
      obtain ⟨P, rfl⟩ := eP.surjective P₀; obtain ⟨r, hr⟩ := h P
      exact ⟨completionEquivOfRingEquiv eK eF hKF P r,
        by rw [← map_mul, ← hr, completionEquivOfRingEquiv_embedding]⟩,
     fun h P ↦ by
      obtain ⟨r, hr⟩ := h (eP P); let eqP := completionEquivOfRingEquiv eK eF hKF P
      exact ⟨eqP.symm r, eqP.injective
        (by rw [map_mul, eqP.apply_symm_apply, ← hr, completionEquivOfRingEquiv_embedding])⟩⟩
  rw [hsq, isSquare_iff_forall_place_completion_type0 hF₀ h2₀ (eF a), ← hloc]

/-- If `a : F` is not a square in a global function field of odd characteristic, then there is a
place `P : Place k F` at which `a` is not a square in `P.Completion`. -/
theorem exists_not_isSquare_completion_of_not_isSquare {a : F} (ha : ¬ IsSquare a) :
    ∃ P : Place k F, ¬ IsSquare (P.completionEmbedding a) := by
  by_contra hall; push Not at hall
  exact ha ((isSquare_iff_forall_place_completion hF h2 a).2 hall)

/-- **Quadratic Norm Local-Global Principle** (arbitrary universes, all `d : F`):
for any `d : F` and `a : Fˣ`, `a = x² - d y²` is solvable in `F` iff it is solvable in every
completion `P.Completion` (including `d = 0` via the global square theorem and `IsSquare d`). -/
theorem exists_sq_sub_mul_sq_iff_forall_place_completion (d : F) (a : Fˣ) :
    (∃ x y : F, (a : F) = x ^ 2 - d * y ^ 2) ↔
      ∀ P : Place k F, ∃ x y : P.Completion,
        P.completionEmbedding (a : F) = x ^ 2 - P.completionEmbedding d * y ^ 2 := by
  by_cases hd0 : d = 0
  · subst hd0; simp only [zero_mul, sub_zero, map_zero, exists_const, pow_two]
    exact isSquare_iff_forall_place_completion hF h2 (a : F)
  by_cases hdsq : IsSquare d
  · obtain ⟨r, hr⟩ := hdsq; have hr0 : r ≠ 0 := fun h ↦ hd0 (by simp [hr, h])
    have hsol : ∃ x y : F, (a : F) = x ^ 2 - d * y ^ 2 :=
      ⟨((a : F) + 1) / 2, ((a : F) - 1) / (2 * r), by rw [hr]; field_simp [h2, hr0]; ring⟩
    exact ⟨fun _ P ↦ let ⟨x, y, hxy⟩ := hsol; ⟨P.completionEmbedding x, P.completionEmbedding y,
      by rw [hxy, map_sub, map_pow, map_mul, map_pow]⟩, fun _ ↦ hsol⟩
  · let _ : Fact (¬ IsSquare d) := ⟨hdsq⟩; let L := QuadraticAlgebra F d 0
    have _ : Algebra.IsQuadraticExtension F L := ⟨QuadraticAlgebra.finrank_eq_two d 0⟩
    have _ := isGalois_quadraticAlgebra h2 hdsq; have _ := isCyclic_quadraticAlgebra h2 hdsq
    have hθ : (QuadraticAlgebra.omega : L) ∉ Set.range (algebraMap F L) := fun ⟨_, hx⟩ ↦ by
      have h := congrArg QuadraticAlgebra.im hx
      rw [QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.im_omega] at h; exact zero_ne_one h
    have hθ2 : (QuadraticAlgebra.omega : L) ^ 2 = algebraMap F L d := by
      rw [QuadraticAlgebra.omega_pow_two_eq_add, zero_smul, add_zero,
        Algebra.algebraMap_eq_smul_one]
    have hmemL : a ∈ (Algebra.normUnits F : Lˣ →* Fˣ).range ↔ a ∈ normGroup F L := by
      rw [mem_normGroup_iff]
      exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, hu ▸ (Algebra.coe_normUnits F u).symm⟩,
        fun ⟨u, hu⟩ ↦ ⟨u, Units.ext ((Algebra.coe_normUnits F u).trans hu)⟩⟩
    rw [← mem_normGroup_iff_exists_sq_sub_mul_sq L hθ hθ2 a, ← hmemL,
      isGlobalNorm_iff_forall_baseChange_norm hF a]
    refine forall_congr' fun P ↦ ?_
    rw [TauCeti.Algebra.mem_range_normUnits_baseChange_iff_exists_sq_sub_mul_sq P.Completion hθ hθ2]
    simp [algebraMap_fieldCompletion_eq]

/-- **Quadratic Norm Local-Global Principle** in terms of `placeHilbertSymbol`: for units
`d, a ∈ Fˣ`, `a = x² - d y²` is solvable in `F` iff `(d, a)_P = 1` at every place `P`. -/
theorem exists_sq_sub_mul_sq_iff_forall_placeHilbertSymbol_eq_one (d a : Fˣ) :
    (∃ x y : F, (a : F) = x ^ 2 - (d : F) * y ^ 2) ↔
      ∀ P : Place k F, placeHilbertSymbol P d a = 1 := by
  simp_rw [placeHilbertSymbol_eq_one_iff]
  exact exists_sq_sub_mul_sq_iff_forall_place_completion hF h2 (d : F) a

end GlobalSquareTheorems

end GlobalSquareAndQuadratic

/-! ### 4. Global Hilbert reciprocity and Hasse invariant product formula -/

section HilbertReciprocity

variable {k : Type*} [Field k] [Finite k]

private def quadCharUnit : kˣ →* ℤˣ := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  exact { toFun := fun u ↦ Units.mkOfMulEqOne (quadraticChar k (u : k)) (quadraticChar k (u : k))
            (by rw [← sq]; exact quadraticChar_sq_one u.ne_zero)
          map_one' := Units.ext (by simp)
          map_mul' := fun a b ↦ Units.ext (map_mul (quadraticChar k) (a : k) (b : k)) }

private theorem quadCharUnit_eq_one_iff (u : kˣ) : quadCharUnit u = 1 ↔ IsSquare u := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  rw [Units.ext_iff, Units.val_one]; change quadraticChar k (u : k) = 1 ↔ IsSquare u
  rw [quadraticChar_one_iff_isSquare u.ne_zero, Units.isSquare_coe_iff]

private theorem isSquare_norm_iff_of_finite {E : Type*} [Field E] [Algebra k E]
    [FiniteDimensional k E] (h2k : (2 : k) ≠ 0) {x : E} (hx : x ≠ 0) :
    IsSquare (Algebra.norm k x) ↔ IsSquare x := by
  let _ : Fintype k := Fintype.ofFinite k; have _ : Finite E := Module.finite_of_finite k
  let _ : Fintype E := Fintype.ofFinite E
  have hck : ringChar k ≠ 2 := fun hc ↦ h2k (by exact_mod_cast hc ▸ ringChar.Nat.cast_ringChar)
  have hcE : ringChar E ≠ 2 := fun hc ↦ h2k ((algebraMap k E).injective <| by
    rw [map_ofNat, map_zero]; exact_mod_cast hc ▸ ringChar.Nat.cast_ringChar (R := E))
  rw [FiniteField.isSquare_iff hck (Algebra.norm_ne_zero_iff.mpr hx),
    FiniteField.isSquare_iff hcE hx]
  set q := Fintype.card k; set d := Module.finrank k E
  have hcardE : Fintype.card E = q ^ d := by
    simpa [q, d] using Fintype.card_congr (Module.finBasis k E).equivFun.toEquiv
  have hnorm_pow : algebraMap k E (Algebra.norm k x) = x ^ (∑ i ∈ Finset.range d, q ^ i) := by
    rw [Algebra.norm_eq_prod_automorphisms]
    let e := Equiv.ofBijective _ (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k E)
    calc ∏ σ : E ≃ₐ[k] E, σ x
        = ∏ i : Fin d, (FiniteField.frobeniusAlgEquivOfAlgebraic k E ^ i.1) x :=
          (Fintype.prod_equiv e _ _ (fun _ ↦ rfl)).symm
      _ = ∏ i : Fin d, x ^ (q ^ i.1) := Finset.prod_congr rfl fun i _ ↦ by
          clear e; induction i.1 with
          | zero => simp
          | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih,
              FiniteField.frobeniusAlgEquivOfAlgebraic_apply, ← pow_mul, ← pow_succ]
      _ = ∏ i ∈ Finset.range d, x ^ (q ^ i) := (Finset.prod_range (fun i ↦ x ^ q ^ i)).symm
      _ = x ^ (∑ i ∈ Finset.range d, q ^ i) := Finset.prod_pow_eq_pow_sum _ _ _
  have hgeom : (q - 1) * (∑ i ∈ Finset.range d, q ^ i) = q ^ d - 1 := by
    have hq1 : 1 ≤ q := Fintype.card_pos; have hqd1 : 1 ≤ q ^ d := Nat.one_le_pow d q hq1
    zify [hq1, hqd1]; rw [mul_comm]; simpa [Nat.cast_sum, Nat.cast_pow] using geom_sum_mul (q : ℤ) d
  have _ : q % 2 = 1 := FiniteField.odd_card_of_char_ne_two hck
  have _ : q ^ d % 2 = 1 := hcardE ▸ FiniteField.odd_card_of_char_ne_two hcE
  have hexp : (q / 2) * (∑ i ∈ Finset.range d, q ^ i) = q ^ d / 2 := by
    have _ : 2 * ((q / 2) * (∑ i ∈ Finset.range d, q ^ i)) = q ^ d - 1 := by
      rw [← mul_assoc, show 2 * (q / 2) = q - 1 by omega, hgeom]
    omega
  have hpow : algebraMap k E ((Algebra.norm k x) ^ (q / 2)) = x ^ (Fintype.card E / 2) := by
    rw [map_pow, hnorm_pow, ← pow_mul, mul_comm, hexp, hcardE]
  exact ⟨fun h ↦ by rw [← hpow, h, map_one],
    fun h ↦ (algebraMap k E).injective (by rw [hpow, h, map_one])⟩

private theorem placeHilbertSymbol_eq_quadCharUnit_of_ord_eq_zero
    {F : Type*} [Field F] [Algebra k F] (hF : IsFunctionField k F)
    (h2 : (2 : F) ≠ 0) (P : Place k F) {a b : Fˣ} (ha : P.ord (a : F) = 0) :
    placeHilbertSymbol P a b = quadCharUnit (P.normResidue a ha) ^ P.ord (b : F) := by
  have h2k : (2 : k) ≠ 0 := fun h ↦ h2 (by rw [← map_ofNat (algebraMap k F) 2, h, map_zero])
  have _ := isNonarchimedeanLocalField_completion hF P
  have _ : FiniteDimensional k P.ResidueField := P.finiteDimensional_residueField hF
  obtain ⟨u, hu⟩ := mem_integer_of_ord_eq_zero P ha
  obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer P.Completion
  set β : ℤ := P.ord (b : F)
  let bC : P.Completionˣ := Units.map (P.completionEmbedding : F →* P.Completion) b
  let sub : 𝒪[P.Completion] →* P.Completion := Subring.subtype 𝒪[P.Completion]
  have hπ_ord : P.completionPlace.ord (π : P.Completion) = 1 := by
    rw [← toAdd_normalizedValuation_completion P π, (TauCeti.isUniformizer_def π).1 hπ]; simp
  have hv_ord : P.completionPlace.ord ((π ^ (-β) * bC : P.Completionˣ) : P.Completion) = 0 := by
    rw [Units.val_mul, P.completionPlace.ord_mul (Units.ne_zero _) (Units.ne_zero _),
      Units.val_zpow_eq_zpow_val, P.completionPlace.ord_zpow, hπ_ord,
      show P.completionPlace.ord (bC : P.Completion) = β from P.ord_completionEmbedding (b : F)]
    ring
  let v : 𝒪[P.Completion]ˣ := TauCeti.unitFiltrationZeroEquivIntegerUnits
    ⟨_, (mem_unitFiltration_zero_completion_iff_ord_eq_zero P).2 hv_ord⟩
  have hv_eq : bC = π ^ β * Units.map sub v := Units.ext <| by
    rw [Units.val_mul, show (Units.map sub v : P.Completion) =
      ((π ^ (-β) * bC : P.Completionˣ) : P.Completion) by simp [v, sub], Units.val_mul, ← mul_assoc,
      ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero]; simp
  have hform : placeHilbertSymbol P a b = TauCeti.Units.oddResidueSign u ^ β := by
    rw [placeHilbertSymbol_def]; change TauCeti.hilbertSymbol _ bC = _
    rw [show Units.map (P.completionEmbedding : F →* P.Completion) a =
        π ^ (0 : ℤ) * Units.map sub u by rw [zpow_zero, one_mul, hu], hv_eq]
    simpa [sub] using
      TauCeti.hilbertSymbol_oddResidue_formula (isUnit_two_completionIntegers P h2) hπ 0 β u v
  rw [hform]; congr 1
  have hres_eq : residueFieldEquivValuativeCompletion P (P.residueUnit a ha : P.ResidueField) =
      (Units.map (IsLocalRing.residue 𝒪[P.Completion] : 𝒪[P.Completion] →* 𝓀[P.Completion]) u :
        𝓀[P.Completion]) := by
    rw [Place.coe_residueUnit, residueFieldEquivValuativeCompletion_apply_residue]
    exact congrArg (IsLocalRing.residue 𝒪[P.Completion])
      (Subtype.ext (by simpa using (congrArg Units.val hu).symm))
  have hsq_iff : IsSquare (Units.map
      (IsLocalRing.residue 𝒪[P.Completion] : 𝒪[P.Completion] →* 𝓀[P.Completion]) u) ↔
      IsSquare (P.normResidue a ha) := by
    let eR := residueFieldEquivValuativeCompletion P
    have hmap_sq : IsSquare (eR (P.residueUnit a ha : P.ResidueField)) ↔
        IsSquare (P.residueUnit a ha : P.ResidueField) :=
      ⟨fun ⟨r, hr⟩ ↦ ⟨eR.symm r, eR.injective (by rw [map_mul, eR.apply_symm_apply, ← hr])⟩,
       fun ⟨r, hr⟩ ↦ ⟨eR r, by rw [← map_mul, ← hr]⟩⟩
    rw [← Units.isSquare_coe_iff, ← hres_eq, hmap_sq,
      ← isSquare_norm_iff_of_finite h2k (Units.ne_zero _), ← Place.coe_normResidue,
      Units.isSquare_coe_iff]
  by_cases hs : IsSquare (P.normResidue a ha)
  · rw [(TauCeti.Units.oddResidueSign_eq_one_iff u).2 (hsq_iff.2 hs),
      (quadCharUnit_eq_one_iff _).2 hs]
  · rw [Int.units_ne_iff_eq_neg.1 fun h ↦
        hs (hsq_iff.1 ((TauCeti.Units.oddResidueSign_eq_one_iff u).1 h)),
      Int.units_ne_iff_eq_neg.1 fun h ↦ hs ((quadCharUnit_eq_one_iff _).1 h)]

private theorem finprod_placeHilbertSymbol_eq_one_of_disjoint
    {F : Type*} [Field F] [Algebra k F] (hF : IsFunctionField k F) (h2 : (2 : F) ≠ 0) {a b : Fˣ}
    (hdisj : Disjoint (Divisor.principal hF a).support (Divisor.principal hF b).support) :
    ∏ᶠ P : Place k F, placeHilbertSymbol P a b = 1 := by
  classical
  have hside (x y : Fˣ)
      (hd : Disjoint (Divisor.principal hF x).support (Divisor.principal hF y).support) :
      ∏ P ∈ (Divisor.principal hF y).support, placeHilbertSymbol P x y =
        quadCharUnit (Divisor.eval (Divisor.principal hF y) x) := by
    rw [Divisor.eval_eq_finsuppProd, Finsupp.prod, map_prod]
    refine Finset.prod_congr rfl fun P hP ↦ ?_
    have hx0 : P.ord (x : F) = 0 := by
      simpa [Divisor.mem_support_principal_iff hF] using Finset.disjoint_right.mp hd hP
    rw [placeHilbertSymbol_eq_quadCharUnit_of_ord_eq_zero hF h2 P hx0,
      map_zpow, Place.normResidueOrOne_of_ord_eq_zero hx0]
    exact congrArg (quadCharUnit (P.normResidue x hx0) ^ ·) (Divisor.coeff_principal hF y P).symm
  have hsupp : Function.mulSupport (fun P : Place k F ↦ placeHilbertSymbol P a b) ⊆
      (((Divisor.principal hF a).support ∪ (Divisor.principal hF b).support :
        Finset (Place k F)) : Set (Place k F)) := fun P hP ↦ by
    by_contra hnot; simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, not_or,
      Divisor.mem_support_principal_iff hF, not_ne_iff] at hnot
    exact hP (placeHilbertSymbol_eq_one_of_ord_eq_zero hF h2 P hnot.1 hnot.2)
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp, Finset.prod_union hdisj, hside a b hdisj,
    Finset.prod_congr rfl (fun P _ ↦ placeHilbertSymbol_comm h2 P a b),
    hside b a hdisj.symm, Divisor.eval_principal_comm hF hdisj]
  rcases Int.units_eq_one_or (quadCharUnit (Divisor.eval (Divisor.principal hF a) b)) with h | h <;>
    simp [h]

/-- **Global Hilbert Reciprocity** (product formula) for any global function field of odd
characteristic: `∏ᶠ P : Place k F, (a, b)_P = 1` for all `a, b ∈ Fˣ`. -/
theorem finprod_placeHilbertSymbol_eq_one {F : Type*} [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (h2 : (2 : F) ≠ 0) (a b : Fˣ) :
    ∏ᶠ P : Place k F, placeHilbertSymbol P a b = 1 := by
  classical
  by_cases ha_sq : IsSquare (a : F)
  · exact finprod_eq_one_of_forall_eq_one fun P ↦
      placeHilbertSymbol_eq_one_of_isSquare_left h2 P (Units.isSquare_coe_iff.1 ha_sq) b
  obtain ⟨t₀, ht₀_ne, ht₀⟩ := Place.exists_ne_zero_forall_mem_ord_eq
    (Divisor.principal hF b).support (fun P ↦ -(P.ord (a : F) / 2))
  let t : Fˣ := Units.mk0 t₀ ht₀_ne; let a₁ : Fˣ := a * t ^ 2
  have ha₁_ns : ¬ IsSquare (a₁ : F) := fun ⟨z, hz⟩ ↦ ha_sq ⟨z / t₀, by
    rw [show (a₁ : F) = (a : F) * t₀ ^ 2 by simp [a₁, t]] at hz
    rw [div_mul_div_comm, ← hz, ← sq, mul_div_cancel_right₀ _ (pow_ne_zero 2 ht₀_ne)]⟩
  have ha₁_odd (P : Place k F) (hPa₁ : P ∈ (Divisor.principal hF a₁).support)
      (hbne : P.ord (b : F) ≠ 0) : P.ord (a₁ : F) = 1 := by
    have _ := (Divisor.mem_support_principal_iff hF).1 hPa₁
    have _ : P.ord (a₁ : F) = P.ord (a : F) + 2 * (-(P.ord (a : F) / 2)) := by
      simp [a₁, t, P.ord_mul a.ne_zero (pow_ne_zero 2 ht₀_ne), P.ord_pow,
        ht₀ P ((Divisor.mem_support_principal_iff hF).2 hbne)]
    omega
  let U := (Divisor.principal hF a₁).support
  let rx (P : Place k F) : ℤ := if P.ord (b : F) = 0 then 0
    else if (-P.ord (b : F)) % 2 = 0 then (-P.ord (b : F)) / 2 else (-P.ord (b : F)) / 2 + 1
  let ry (P : Place k F) : ℤ :=
    if P.ord (b : F) = 0 then |P.ord (a₁ : F)| + 1 else (-P.ord (b : F)) / 2
  obtain ⟨x, hx_ne, hx⟩ := Place.exists_ne_zero_forall_mem_ord_eq U rx
  obtain ⟨y, hy_ne, hy⟩ := Place.exists_ne_zero_forall_mem_ord_eq U ry
  have hn_ne : x ^ 2 - (a₁ : F) * y ^ 2 ≠ 0 := fun h0 ↦ ha₁_ns ⟨x / y, by
    rw [div_mul_div_comm, ← sq, ← sq]
    exact (eq_div_iff (pow_ne_zero 2 hy_ne)).2 (sub_eq_zero.1 h0).symm⟩
  let n : Fˣ := Units.mk0 (x ^ 2 - (a₁ : F) * y ^ 2) hn_ne
  have hord_n (P : Place k F) (hP : P ∈ U) : P.ord (n : F) = -P.ord (b : F) := by
    have hx_ord : P.ord (x ^ 2) = 2 * rx P := by rw [P.ord_pow, hx P hP]; norm_cast
    have hay_ord : P.ord (-((a₁ : F) * y ^ 2)) = P.ord (a₁ : F) + 2 * ry P := by
      rw [P.ord_neg, P.ord_mul a₁.ne_zero (pow_ne_zero 2 hy_ne), P.ord_pow, hy P hP]; ring
    have hboth : P.ord (x ^ 2) ≠ P.ord (-((a₁ : F) * y ^ 2)) ∧
        min (P.ord (x ^ 2)) (P.ord (-((a₁ : F) * y ^ 2))) = -P.ord (b : F) := by
      rw [hx_ord, hay_ord]; by_cases hb0 : P.ord (b : F) = 0
      · have _ := abs_nonneg (P.ord (a₁ : F)); have _ := neg_le_abs (P.ord (a₁ : F))
        simp only [rx, ry, hb0, ↓reduceIte]; constructor <;> omega
      · have ha1 := ha₁_odd P hP hb0; simp only [rx, ry, hb0, ↓reduceIte, ha1]
        split_ifs <;> constructor <;> omega
    rw [show (n : F) = x ^ 2 + -((a₁ : F) * y ^ 2) by simp [n, sub_eq_add_neg],
      P.ord_add_eq_min_of_ord_ne (pow_ne_zero 2 hx_ne)
        (neg_ne_zero.2 (mul_ne_zero a₁.ne_zero (pow_ne_zero 2 hy_ne))) hboth.1, hboth.2]
  have hdisj : Disjoint U (Divisor.principal hF (b * n)).support :=
    Finset.disjoint_left.2 fun P hPa₁ hPbn ↦ (Divisor.mem_support_principal_iff hF).1 hPbn <| by
      rw [Units.val_mul, P.ord_mul b.ne_zero n.ne_zero, hord_n P hPa₁, add_neg_cancel]
  have hsym_eq (P : Place k F) : placeHilbertSymbol P a b = placeHilbertSymbol P a₁ (b * n) := by
    rw [placeHilbertSymbol_mul_right hF h2 P a₁ b n,
      (placeHilbertSymbol_eq_one_iff P a₁ n).2 ⟨P.completionEmbedding x, P.completionEmbedding y,
        by simp [n, map_sub, map_pow, map_mul]⟩, mul_one, placeHilbertSymbol_mul_sq_left]
  simp_rw [hsym_eq]; exact finprod_placeHilbertSymbol_eq_one_of_disjoint hF h2 hdisj

/-- **Global Hasse Invariant Product Formula**: for every regular quadratic form class
`c : RegularFormClass F` over a global function field of odd characteristic,
`∏ᶠ P : Place k F, placeLocalHasse hF P c = 1`. -/
theorem finprod_placeLocalHasse_eq_one {F : Type*} [Field F] [Algebra k F]
    (hF : IsFunctionField k F) [Invertible (2 : F)] (c : RegularFormClass F) :
    ∏ᶠ P : Place k F, placeLocalHasse hF P c = 1 := by
  have h2 : (2 : F) ≠ 0 := Invertible.ne_zero (2 : F)
  induction c using Quotient.inductionOn with
  | h p =>
    simp_rw [placeLocalHasse_mk]
    have hfin (i j : Fin p.1) := finite_mulSupport_placeHilbertSymbol hF h2 (p.2 i) (p.2 j)
    have hfin_outer (i : Fin p.1) : (Function.mulSupport fun P : Place k F ↦
        ∏ j ∈ Finset.Ioi i, placeHilbertSymbol P (p.2 i) (p.2 j)).Finite :=
      ((Finset.Ioi i).finite_toSet.biUnion fun j _ ↦ hfin i j).subset fun P hP ↦ by
        by_contra hnot; exact hP (Finset.prod_eq_one fun j hj ↦ by
          by_contra hne; exact hnot (Set.mem_biUnion hj hne))
    rw [finprod_prod_comm Finset.univ _ (fun i _ ↦ hfin_outer i)]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [finprod_prod_comm (Finset.Ioi i) _ (fun j _ ↦ hfin i j)]
    exact Finset.prod_eq_one fun j _ ↦ finprod_placeHilbertSymbol_eq_one hF h2 (p.2 i) (p.2 j)

end HilbertReciprocity

end TauCeti.FunctionField
