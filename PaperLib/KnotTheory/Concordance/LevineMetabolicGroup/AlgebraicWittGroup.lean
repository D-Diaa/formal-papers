module

public import PaperLib.KnotTheory.Concordance.LevineMetabolicGroup.AlgebraicWittStructure
public import PaperLib.KnotTheory.SeifertMatrix.IntersectionForm

import Mathlib.Algebra.Group.Even
import Mathlib.Data.Int.NatAbs
import PaperLib.KnotTheory.Slice.FoxMilnor

/-!
# Levine's Abelian Witt Theorem, Order Witnesses, and Fox--Milnor Normalization

Establishes universe-polymorphic `IsKnotSeifertMatrix` Fox--Milnor factorization, non-metabolicity
of `3₁`, infinite `ℤ`-order of `[3₁]` in canonical `AlgebraicConcordanceGroup`, Levine's combined
abelian Witt theorem including transpose invariance `[Xᵀ] = [X]` and `-[X] = [-Xᵀ]`, and the
normalized Fox--Milnor theorem distinguishing `4₁` from the slice knot `6₁` under standard Lean
axioms.

## Main results

- `PaperLib.KnotTheory.ConcordanceUnknotLegend.IsMetabolicSeifertMatrix.foxMilnor_factorization` and
  `PaperLib.KnotTheory.ConcordanceUnknotLegend.foxMilnor_metabolicAlexander_normFactor`: Fox--Milnor
  factorization `Δ_V(T) = f(T) * f(T⁻¹)` with `f(1)^2 = 1` separating `4₁` from `6₁`.
- `PaperLib.KnotTheory.ConcordanceUnknotLegend.exists_knotSeifertMatrix_nonmetabolic` and
  `PaperLib.KnotTheory.ConcordanceUnknotLegend.trefoil_infinite_order`: non-metabolic and infinite
  `ℤ`-order witnesses on canonical `KnotSeifertMatrix` and `AlgebraicConcordanceGroup`.
- `PaperLib.KnotTheory.ConcordanceUnknotLegend.algebraicConcordanceGroup_abelianWitt`: combined
  Levine abelian Witt theorem.

## References

- R. H. Fox and J. W. Milnor, *Singularities of 2-spheres in 4-space and cobordism of knots*,
  Osaka J. Math. **3** (1966), 257–267.
- J. Levine, *Invariants of knot cobordism*, Invent. Math. **8** (1969), 98–110.
- K. Murasugi, *On a certain numerical invariant of link types*, Trans. Amer. Math. Soc. **117**
  (1965), 387–422.
-/

public section

open Matrix LaurentPolynomial
open TauCeti.KnotTheory
open KnotTheory.ConcordanceTorusVassiliev (AlgebraicConcordanceGroup mk
  tristramLevineSignatureHom)

namespace PaperLib.KnotTheory.ConcordanceUnknotLegend

/-! ### Fox–Milnor Factorization and Order Witnesses in Canonical `𝒢_ℤ` -/

private lemma not_isSquare_five_int : ¬ IsSquare (5 : ℤ) := by
  rintro ⟨k, hk⟩; have hmul : k.natAbs * k.natAbs = 5 := by rw [← Int.natAbs_mul, ← hk]; rfl
  have hlt : k.natAbs < 3 := Nat.lt_of_not_ge fun h3 ↦ by
    have := Nat.mul_le_mul h3 h3; omega
  rcases (by omega : k.natAbs = 0 ∨ k.natAbs = 1 ∨ k.natAbs = 2) with h | h | h <;> simp [h] at hmul

/-- Universe-polymorphic Fox–Milnor factorization: every metabolic knot Seifert matrix `V` has
`Δ_V(T) = f(T) * f(T⁻¹)` with `(f(1))² = 1`. -/
theorem IsMetabolicSeifertMatrix.foxMilnor_factorization {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℤ} (hV : IsMetabolicSeifertMatrix V) (hdet : IsKnotSeifertMatrix V) :
    ∃ f : ℤ[T;T⁻¹], alexander V = f * invert f ∧
      eval₂ (RingHom.id ℤ) (1 : ℤˣ) f ^ 2 = 1 :=
  hV.exists_alexander_eq_mul_invert_and_eval₂_one_sq
    ((isKnotSeifertMatrix_int_iff_isUnit V).mp hdet)

/-- Non-vacuity witness: there exists a canonical `KnotSeifertMatrix` that is not metabolic. -/
theorem exists_knotSeifertMatrix_nonmetabolic :
    ∃ X : KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix,
      ¬ IsMetabolicSeifertMatrix X.val.2 :=
  ⟨KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix.trefoil, by
    rw [KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix.trefoil_val]
    exact not_isMetabolicSeifertMatrix_trefoilSeifertMatrix⟩

/-- Infinite-order witness: `[3₁]` has infinite `ℤ`-order in `AlgebraicConcordanceGroup`. -/
theorem trefoil_infinite_order {n : ℤ} (hn : n ≠ 0) :
    n • mk KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix.trefoil ≠ 0 := by
  intro h0
  have hsig : tristramLevineSignatureHom (-1)
      (n • mk KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix.trefoil) = n * (-2) := by
    rw [map_zsmul,
      KnotTheory.ConcordanceTorusVassiliev.tristramLevineSignatureHom_neg_one_mk_trefoil,
      smul_eq_mul]
  rw [h0, map_zero] at hsig
  omega

/-- **Levine's Abelian Witt Theorem**: `𝒢_ℤ` is an abelian group in which `[V] = 0 ↔` metabolic,
`[Vᵀ] = [V]`, `-[V] = [-V] = [-Vᵀ]`, `[4₁]` has exact order `2`, `[6₁] = 0`, and `[3₁]` has
infinite order. -/
theorem algebraicConcordanceGroup_abelianWitt :
    (∀ X : KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix,
      mk X = 0 ↔ IsMetabolicSeifertMatrix X.val.2) ∧
    (∀ X : KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix,
      mk (knotSeifertTranspose X) = mk X) ∧
    (∀ X : KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix,
      -mk X = mk (-X) ∧ mk (-X) = mk (-knotSeifertTranspose X)) ∧
    (2 • mk KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix.figureEight = 0 ∧
      mk KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix.figureEight ≠ 0) ∧
    mk KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix.stevedore = 0 ∧
    (∀ {n : ℤ}, n ≠ 0 →
      n • mk KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix.trefoil ≠ 0) :=
  ⟨KnotTheory.ConcordanceTorusVassiliev.mk_eq_zero_iff, mk_knotSeifertTranspose,
    fun X ↦ ⟨(KnotTheory.ConcordanceTorusVassiliev.mk_neg X).symm,
      (KnotTheory.ConcordanceTorusVassiliev.mk_neg X).trans
        (neg_mk_eq_neg_knotSeifertTranspose X)⟩,
    ⟨by rw [two_nsmul]
        exact KnotTheory.ConcordanceTorusVassiliev.mk_figureEight_add_mk_figureEight,
      KnotTheory.ConcordanceTorusVassiliev.mk_figureEight_ne_zero⟩,
    KnotTheory.ConcordanceTorusVassiliev.mk_stevedore_eq_zero, fun hn ↦ trefoil_infinite_order hn⟩

/-- **Fox–Milnor Normalized Factorization Theorem**: every metabolic knot Seifert matrix satisfies
`Δ_V(T) = f(T) * f(T⁻¹)` with `f(1)² = 1`, distinguishing the order-`2` non-slice figure-eight
knot (`Δ(-1) = 5` non-square) from the slice stevedore knot (`Δ(T) = (2T - 1)(2T⁻¹ - 1)`). -/
theorem foxMilnor_metabolicAlexander_normFactor :
    (∀ X : KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix,
      IsMetabolicSeifertMatrix X.val.2 →
      ∃ f : ℤ[T;T⁻¹], alexander X.val.2 = f * invert f ∧
        eval₂ (RingHom.id ℤ) (1 : ℤˣ) f ^ 2 = 1) ∧
    (eval₂ (RingHom.id ℤ) (-1 : ℤˣ) (alexander figureEightSeifertMatrix) = 5 ∧
      ¬ IsSquare (5 : ℤ) ∧
      2 • mk KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix.figureEight = 0 ∧
      mk KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix.figureEight ≠ 0) ∧
    (alexander KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix.stevedore.val.2 =
        (2 * T 1 - 1) * invert (2 * T 1 - 1) ∧
      mk KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix.stevedore = 0) :=
  ⟨fun X hmet ↦ IsMetabolicSeifertMatrix.foxMilnor_factorization hmet
      (isKnotSeifertMatrix_iff.mpr X.isKnot),
    ⟨eval₂_neg_one_alexander_figureEightSeifertMatrix, not_isSquare_five_int,
      by rw [two_nsmul]
         exact KnotTheory.ConcordanceTorusVassiliev.mk_figureEight_add_mk_figureEight,
      KnotTheory.ConcordanceTorusVassiliev.mk_figureEight_ne_zero⟩,
    ⟨by rw [KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix.stevedore_val]
        exact alexander_stevedoreSeifertMatrix_factorization,
      KnotTheory.ConcordanceTorusVassiliev.mk_stevedore_eq_zero⟩⟩

end PaperLib.KnotTheory.ConcordanceUnknotLegend
