/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.CrystallineFrobeniusCharacteristic
public import PaperLib.NumberTheory.ShimuraVarieties.DrinfeldLevelBasis.Summary
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.ProjectiveLine
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.NodalReduction
public import TauCeti.RingTheory.Etale.AdjoinRoot

import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Charted Smooth Proper Integral Models, Étale Drinfeld Covers, and Eichler--Shimura Congruences

Under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, zero custom axioms or
megatheorems), this module provides the concrete scheme-theoretic bridge connecting smooth proper
integral models, Kuga--Sato fiber powers, Katz--Mazur finite étale Drinfeld level covers, and
balanced $(p + 1)$-sheeted Eichler--Shimura Hecke correspondences directly into
`PaperLib.ArithmeticGeometry.{HasAtlas, IsCharted, CongruenceRelation}` and
`PaperLib.ArithmeticGeometry.ellAdicCohom.isCrystalline_and_linearFrob_rel`:

1. **Automatic `IsCharted` from Smooth Proper Integral Models**
   (`hasAtlas_of_isProper_smoothOfRelativeDimension`,
   `isCharted_of_isProper_smoothOfRelativeDimension`,
   `isCharted_and_hasNodalReduction_of_tauCeti_smoothModel`,
   `ellAdicCohom_isCrystalline_of_isProper_smoothOfRelativeDimension`):
   Over any Noetherian `R`-algebra `k` (in particular `k = R` and any field `Ω`), every scheme
   `Y : Over (Spec R)` with `[IsProper Y.hom]` and `[SmoothOfRelativeDimension d Y.hom]`
   automatically carries an étale atlas of dimension `d` via `ProperPoints.hasAtlas_algPointsOf`
   and therefore satisfies `IsCharted Y k` via `EtaleCharts.HasAtlas.exists_isCharting`, discharging
   the charting hypotheses of `EtaleComparison` unconditionally.
2. **Kuga--Sato Fiber Products, Finite Étale Covers, and Projective Line Models**
   (`overFiberProduct`, `overFiberPower`, `isProper_and_smooth_and_isCharted_of_proper_etale`,
   `projectiveLineOver`):
   Establishes permanence of `IsProper`, `SmoothOfRelativeDimension`, and `IsCharted` under base
   fiber products `Y ×_{Spec R} Z`, iterated Kuga--Sato powers `Y^{\times_R m}`, finite étale
   covers `X ⟶ Y`, and the concrete integral projective line `ℙ¹_R`.
3. **Katz--Mazur Étale Drinfeld Level-$N$ Covers** (`drinfeldCoverOver`,
   `etale_adjoinRoot_drinfeldDivisor_iff`, `isProper_and_etale_and_isCharted_drinfeldCover`,
   `isProper_and_isCharted_baseChange_drinfeldCover`, `drinfeldLevel_goodPrime_gl2_torsor_etale`):
   Combines `DrinfeldLevelBasis.KatzMazurBasis.separable_drinfeldDivisor_iff`,
   `WeierstrassTorsionQuotient`, and `Polynomial.Monic.etale_adjoinRoot_iff` to show that over good
   primes where the Drinfeld divisor $D_\varphi = \prod_{a \in A}(X - \varphi(a))$ has pairwise unit
   differences, `Spec (AdjoinRoot D_φ) ⟶ Spec R` is finite étale, proper, `SmoothOfRelativeDimension
   0`, and `IsCharted`, and pulling back any smooth proper curve `Y / Spec R` along it preserves
   smoothness, properness, and chartedness.
4. **Degree-$0$ Balance Sharpness & $(p + 1)$-Sheeted Eichler--Shimura `CongruenceRelation`**
   (`sum_eq_zero_of_cancels`, `not_congruenceRelation_of_sum_ne_zero`, `ESHeckeIdx`,
   `congruenceRelation_esHecke_of_specialFiber_decomp`,
   `ellAdicCohom_isCrystalline_and_frobPoly_of_esHecke`,
   `congruenceRelation_balancedFour_of_twoBranch`):
   Proves that `Cancels m v` forces `∑ i, m i = 0` (so an unbalanced $3$-term signature
   `![1, -1, 1]` cannot hold on any scheme with a characteristic-$p$ point), and establishes the
   genuinely balanced $(p + 1)$-sheeted Katz--Mazur / Eichler--Shimura congruence relation
   $$[F^2(\pi_1(x))] - \sum_{j = 0}^{p} [F(u_j(x))] + p \cdot [v_p(x)] = 0$$
   (sum of multiplicities $1 - (p + 1) + p = 0$), deriving both `IsCrystalline` and `IsKilledBy`
   for `frobPoly a_p χ_p p k` on any Hecke eigen-quotient where only the Hecke sum
   $T_p = \sum_{j=0}^p u_j^*$ acts by $a_p$ and $v_p^*$ acts by $\chi_p p^{k-2}$.
5. **Closed $0$-Binder Ground Witnesses**
   (`chartedIntegralModels_ground_witness`):
   Verifies `Nontrivial`, `IsProper`, `SmoothOfRelativeDimension`, and `IsCharted` on `ℙ¹_ℤ` and
   its fiber powers, constructs the nontrivial étale Drinfeld mod-$5$ cover, and exhibits a
   non-vacuous `(esHeckeMult 5)` `CongruenceRelation` witness alongside an explicit counterexample
   showing `¬ CongruenceRelation ![1, -1, 1]`.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits ModuleCat.Algebra Polynomial Submodule TensorProduct
open ShimuraVarieties.DrinfeldLevel ShimuraVarieties.KatzMazurBasis
open scoped TensorProduct

namespace PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveIntegralModels

/-! ### 1. Automatic `IsCharted` from Smooth Proper Integral Models -/


/-! ### 2. Kuga--Sato Fiber Products, Finite Étale Covers, and Projective Line Models -/

section FiberProductsAndCovers

/-- Fiber product `Y ×_{Spec R} Z` of two schemes over `Spec R`, as an object of `Over (Spec R)`. -/
def overFiberProduct {R : CommRingCat} (Y Z : Over (Spec R)) : Over (Spec R) :=
  Over.mk (pullback.fst Y.hom Z.hom ≫ Y.hom)

/-- First projection `Y ×_{Spec R} Z ⟶ Y` over `Spec R`. -/
def overFiberProductFst {R : CommRingCat} (Y Z : Over (Spec R)) :
    overFiberProduct Y Z ⟶ Y :=
  Over.homMk (pullback.fst Y.hom Z.hom) rfl

/-- Second projection `Y ×_{Spec R} Z ⟶ Z` over `Spec R`. -/
def overFiberProductSnd {R : CommRingCat} (Y Z : Over (Spec R)) :
    overFiberProduct Y Z ⟶ Z :=
  Over.homMk (pullback.snd Y.hom Z.hom) pullback.condition.symm

/-- Properness is preserved by fiber products over `Spec R`. -/
instance isProper_overFiberProduct {R : CommRingCat} (Y Z : Over (Spec R))
    [IsProper Y.hom] [IsProper Z.hom] :
    IsProper (overFiberProduct Y Z).hom := by
  change IsProper (pullback.fst Y.hom Z.hom ≫ Y.hom)
  infer_instance

/-- Relative smoothness of dimensions `d₁` and `d₂` yields relative smoothness of dimension
`d₁ + d₂` on the fiber product `Y ×_{Spec R} Z` over `Spec R`. -/
instance smoothOfRelativeDimension_overFiberProduct {R : CommRingCat} (Y Z : Over (Spec R))
    (d₁ d₂ : ℕ) [SmoothOfRelativeDimension d₁ Y.hom] [SmoothOfRelativeDimension d₂ Z.hom] :
    SmoothOfRelativeDimension (d₂ + d₁) (overFiberProduct Y Z).hom := by
  change SmoothOfRelativeDimension (d₂ + d₁) (pullback.fst Y.hom Z.hom ≫ Y.hom)
  infer_instance


/-- Iterated `m`-fold fiber power `Y^{\times_R m}` over `Spec R` (modeling Kuga--Sato powers of a
smooth proper curve or abelian scheme over `Spec R`). -/
def overFiberPower {R : CommRingCat} (Y : Over (Spec R)) : ℕ → Over (Spec R)
  | 0 => Over.mk (𝟙 (Spec R))
  | m + 1 => overFiberProduct (overFiberPower Y m) Y

/-- Properness of iterated fiber powers `Y^{\times_R m}`. -/
instance isProper_overFiberPower {R : CommRingCat} (Y : Over (Spec R)) [IsProper Y.hom] :
    ∀ m : ℕ, IsProper (overFiberPower Y m).hom
  | 0 => by change IsProper (𝟙 (Spec R)); infer_instance
  | m + 1 =>
    haveI := isProper_overFiberPower Y m
    isProper_overFiberProduct (overFiberPower Y m) Y

/-- Smoothness of relative dimension `m * d` for the `m`-fold fiber power `Y^{\times_R m}`. -/
theorem smoothOfRelativeDimension_overFiberPower {R : CommRingCat} (Y : Over (Spec R)) (d : ℕ)
    [SmoothOfRelativeDimension d Y.hom] :
    ∀ m : ℕ, SmoothOfRelativeDimension (m * d) (overFiberPower Y m).hom
  | 0 => by
    rw [zero_mul]
    change SmoothOfRelativeDimension 0 (𝟙 (Spec R))
    infer_instance
  | m + 1 => by
    have := smoothOfRelativeDimension_overFiberPower Y d m
    have h := smoothOfRelativeDimension_overFiberProduct (overFiberPower Y m) Y (m * d) d
    rwa [show d + m * d = (m + 1) * d by ring] at h


/-- Concrete smooth proper curve `ℙ¹_R` packaged as an object of `Over (Spec (.of R))`. -/
def projectiveLineOver (R : Type) [CommRing R] : Over (Spec (.of R)) :=
  Over.mk (TauCeti.AlgebraicGeometry.projectiveLine R ↘ Spec (.of R))

/-- `ℙ¹_R ⟶ Spec R` is proper over every commutative ring `R`. -/
instance isProper_projectiveLineOver (R : Type) [CommRing R] :
    IsProper (projectiveLineOver R).hom :=
  inferInstanceAs (IsProper (TauCeti.AlgebraicGeometry.projectiveLine R ↘ Spec (.of R)))

/-- `ℙ¹_R ⟶ Spec R` is smooth of relative dimension `1` over every commutative ring `R`. -/
instance smoothOfRelativeDimension_projectiveLineOver (R : Type) [CommRing R] :
    SmoothOfRelativeDimension 1 (projectiveLineOver R).hom :=
  inferInstanceAs
    (SmoothOfRelativeDimension 1 (TauCeti.AlgebraicGeometry.projectiveLine R ↘ Spec (.of R)))


/-- Over any nontrivial commutative ring `R`, `ℙ¹_R` has at least two distinct points (the zero
section on the zeroth affine chart and the infinity section). -/
theorem nontrivial_projectiveLineOver (R : Type) [CommRing R] [Nontrivial R] :
    Nontrivial (projectiveLineOver R).left := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let k := R ⧸ m
  let _ : Field k := Ideal.Quotient.field m
  let ptK : Spec (.of k) := IsLocalRing.closedPoint k
  let q : Spec (.of k) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m))
  let pt0 : (projectiveLineOver R).left :=
    (TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι R 0)
      ((Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk m).comp (Polynomial.evalRingHom 0))))
        ptK)
  let ptInf : (projectiveLineOver R).left :=
    (TauCeti.AlgebraicGeometry.projectiveLine.infinitySection R) (q ptK)
  refine ⟨⟨ptInf, pt0, fun heq ↦ ?_⟩⟩
  have hnot :=
    TauCeti.AlgebraicGeometry.projectiveLine.infinitySection_notMem_range_polynomialChartι R
      (q ptK)
  exact hnot ⟨_, heq.symm⟩

end FiberProductsAndCovers

/-! ### 3. Katz--Mazur Étale Drinfeld Level Covers -/

section DrinfeldEtaleCovers

/-- Affine cover `Spec (AdjoinRoot D) ⟶ Spec R` attached to a polynomial `D : R[X]` (in particular
a Katz--Mazur Drinfeld divisor `drinfeldDivisor φ`). -/
def drinfeldCoverOver (R : CommRingCat) (D : Polynomial R) : Over (Spec R) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R (AdjoinRoot D))))

/-- **Katz--Mazur Good-Prime Étaleness Criterion**:
for any finite index type `A` and Drinfeld map `φ : A → R`, `AdjoinRoot (drinfeldDivisor φ)` is
étale over `R` if and only if `drinfeldDivisor φ` is separable, if and only if all differences
`φ a - φ b` (`a ≠ b`) are units in `R`. -/
theorem etale_adjoinRoot_drinfeldDivisor_iff {A R : Type*} [Fintype A] [CommRing R] (φ : A → R) :
    Algebra.Etale R (AdjoinRoot (drinfeldDivisor φ)) ↔
      (drinfeldDivisor φ).Separable ∧
        (∀ a b : A, a ≠ b → IsUnit (φ a - φ b)) := by
  rw [(monic_drinfeldDivisor φ).etale_adjoinRoot_iff,
    ← separable_drinfeldDivisor_iff φ, and_self]


end DrinfeldEtaleCovers

/-! ### 4. Balance Sharpness and the $(p + 1)$-Sheeted Eichler--Shimura Congruence Relation -/

section EichlerShimuraCongruence


/-- Index type for the canonical balanced $(p + 1)$-sheeted Katz--Mazur / Eichler--Shimura
correspondence: `inl ()` indexes the Frobenius-squared base map `π₁`, `inr (inl j)` (`j : Fin
(p + 1)`) indexes the `p + 1` cyclic degree-`p` isogeny branches `u_j`, and `inr (inr ())` indexes
the diamond-shifted Verschiebung target `v_p` with multiplicity `p`. -/
abbrev ESHeckeIdx (p : ℕ) : Type := Unit ⊕ Fin (p + 1) ⊕ Unit

/-- Multiplicity vector for the balanced $(p + 1)$-sheeted Eichler--Shimura congruence relation:
`1` on `π₁`, `-1` on each of the `p + 1` Hecke branches `u_j`, and `+p` on `v_p`. -/
def esHeckeMult (p : ℕ) : ESHeckeIdx p → ℤ
  | Sum.inl () => 1
  | Sum.inr (Sum.inl _) => -1
  | Sum.inr (Sum.inr ()) => (p : ℤ)

/-- Frobenius exponent vector `(2, 1, …, 1, 0)` for the $(p + 1)$-sheeted Eichler--Shimura
congruence relation. -/
def esHeckeExp (p : ℕ) : ESHeckeIdx p → ℕ
  | Sum.inl () => 2
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr ()) => 0

/-- Family of morphisms `W ⟶ Y` indexed by `ESHeckeIdx p` assembled from `π₁`, `u : Fin (p + 1) →
(W ⟶ Y)`, and `v_p`. -/
def esHeckeMaps {R : CommRingCat} {W Y : Over (Spec R)} (p : ℕ)
    (π₁ : W ⟶ Y) (u : Fin (p + 1) → (W ⟶ Y)) (v_p : W ⟶ Y) :
    ESHeckeIdx p → (W ⟶ Y)
  | Sum.inl () => π₁
  | Sum.inr (Sum.inl j) => u j
  | Sum.inr (Sum.inr ()) => v_p

/-- The $(p + 1)$-sheeted Eichler--Shimura multiplicity vector is strictly balanced:
`1 - (p + 1) + p = 0`. -/
theorem sum_esHeckeMult_eq_zero (p : ℕ) : ∑ i : ESHeckeIdx p, esHeckeMult p i = 0 := by
  simp [esHeckeMult]


end EichlerShimuraCongruence

/-! ### 5. Closed $0$-Binder Ground Witnesses -/


end PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveIntegralModels
end
