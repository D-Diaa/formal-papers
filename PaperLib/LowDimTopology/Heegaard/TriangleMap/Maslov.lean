module

public import PaperLib.LowDimTopology.Heegaard.TriangleMap.Basic

import Mathlib.Algebra.BigOperators.Field

/-!
# Boundary-Intersection Pairings and Sarkar's Triangle Maslov Index

This module develops boundary-intersection quadratic forms and Sarkar's combinatorial Maslov index
for Whitney triangles on a pointed Heegaard triple region system
`T : TauCeti.HeegaardTripleRegionSystem n PointAB PointBC PointAC Region Basepoint`:

1. **Corner-averaged boundary pairings**: `boundaryPairingAB`, `boundaryPairingBC`, and
   `boundaryPairingCA`, sign-reversal under crossing compatibility (`boundaryPairingAB_eq_neg_beta`,
   `boundaryPairingBC_eq_neg_gamma`, `boundaryPairingCA_eq_neg_alpha`), invariance under negation
   and adding `1`, and `1 / 4`-integrality.
2. **Cyclic summation-by-parts identities**: on any `IsTriangleDomain x y w D`, the differences
   `boundaryPairingAB D - boundaryPairingCA D`, `boundaryPairingBC D - boundaryPairingAB D`, and
   `boundaryPairingCA D - boundaryPairingBC D` equal the corresponding generator point-measure
   differences.
3. **Sarkar's `ℤ/3ℤ`-symmetric triangle Maslov index**: `triangleMaslovIndex`, whole-surface shift
   `+ 2`, all three single-corner formulas (`triangleMaslovIndex_eq_ca`,
   `triangleMaslovIndex_eq_ab`, `triangleMaslovIndex_eq_bc`), `1 / 4`-integrality on triangle
   domains, and disk-triangle juxtaposition additivity along `(Σ, α, β)`, `(Σ, β, γ)`, and
   `(Σ, α, γ)`.

## Main declarations

In `HeegaardTripleRegionSystem`:
- `boundaryPairingAB`, `boundaryPairingBC`, `boundaryPairingCA`, `boundaryPairingAB_eq_neg_beta`,
  `boundaryPairingBC_eq_neg_gamma`, `boundaryPairingCA_eq_neg_alpha`.
- `IsTriangleDomain.boundaryPairingAB_sub_boundaryPairingCA`,
  `IsTriangleDomain.boundaryPairingBC_sub_boundaryPairingAB`,
  `IsTriangleDomain.boundaryPairingCA_sub_boundaryPairingBC`.
- `triangleMaslovIndex`, `triangleMaslovIndex_add_one`, `triangleMaslovIndex_add_one_eq_add_two`,
  `IsTriangleDomain.triangleMaslovIndex_eq_ca`, `IsTriangleDomain.triangleMaslovIndex_eq_ab`,
  `IsTriangleDomain.triangleMaslovIndex_eq_bc`,
  `IsTriangleDomain.triangleMaslovIndex_mem_zmultiples_inv_four`.
- `IsAlphaBetaDomainBetween.triangleMaslovIndex_add`,
  `IsBetaGammaDomainBetween.triangleMaslovIndex_add`,
  `IsTriangleDomain.triangleMaslovIndex_add_isAlphaGammaDomainBetween`.
-/

@[expose] public section

open Finset TauCeti
open TauCeti.HeegaardTripleRegionSystem (IsCrossingCompatible isCrossingCompatible_iff
  alphaBoundary_apply alphaArcBoundary_apply betaBoundary_apply betaArcBoundary_apply
  gammaBoundary_apply gammaArcBoundary_apply
  IsTriangleDomain isTriangleDomain_iff IsAlphaBetaDomainBetween isAlphaBetaDomainBetween_iff
  IsBetaGammaDomainBetween isBetaGammaDomainBetween_iff
  IsAlphaGammaDomainBetween isAlphaGammaDomainBetween_iff)

namespace HeegaardTripleRegionSystem

universe u₁ u₂ u₃ v w

section BoundaryPairingAndMaslov

variable {n : ℕ} {PointAB : Type u₁} {PointBC : Type u₂} {PointAC : Type u₃} {Region : Type v}
  {Basepoint : Type w}
  (T : HeegaardTripleRegionSystem n PointAB PointBC PointAC Region Basepoint)

section BoundaryPairing

private def curveCrossingTerm {A : Type*} (aNext : Equiv.Perm A) (aLeft aRight : A → Region)
    (D E : Region → ℤ) (q : A) : ℚ :=
  (((D (aLeft (aNext.symm q)) - D (aRight (aNext.symm q)) : ℤ) : ℚ) +
      ((D (aLeft q) - D (aRight q) : ℤ) : ℚ)) *
    (((E (aLeft q) : ℚ) + E (aRight q)) -
      ((E (aLeft (aNext.symm q)) : ℚ) + E (aRight (aNext.symm q))))

private theorem crossingCompatible_curveCrossingTerm_add_eq_zero {A B : Type*}
    {aNext : Equiv.Perm A} {aLeft aRight : A → Region}
    {bNext : Equiv.Perm B} {bLeft bRight : B → Region} {a₀ : A} {b₀ : B}
    (h : IsCrossingCompatible aNext aLeft aRight bNext bLeft bRight a₀ b₀) (D E : Region → ℤ) :
    curveCrossingTerm aNext aLeft aRight D E a₀ +
      curveCrossingTerm bNext bLeft bRight E D b₀ = 0 := by
  dsimp only [curveCrossingTerm]; push_cast
  rcases isCrossingCompatible_iff.mp h with ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩ <;>
    · rw [h₁, h₂, h₃, h₄]; ring

private theorem isCrossingCompatible_symm {A B : Type*} {aNext : Equiv.Perm A}
    {aLeft aRight : A → Region} {bNext : Equiv.Perm B} {bLeft bRight : B → Region} {a₀ : A} {b₀ : B}
    (h : IsCrossingCompatible aNext aLeft aRight bNext bLeft bRight a₀ b₀) :
    IsCrossingCompatible bNext bLeft bRight aNext aLeft aRight b₀ a₀ :=
  isCrossingCompatible_iff.mpr <| (isCrossingCompatible_iff.mp h).elim
    (fun ⟨h₁, h₂, h₃, h₄⟩ ↦ Or.inr ⟨h₂.symm, h₄.symm, h₁.symm, h₃.symm⟩)
    (fun ⟨h₁, h₂, h₃, h₄⟩ ↦ Or.inl ⟨h₃.symm, h₁.symm, h₄.symm, h₂.symm⟩)

private theorem sum_neg_curveCrossingTerm_of_compatible {A B P : Type*} [Fintype P]
    {aNext : Equiv.Perm A} {aLeft aRight : A → Region}
    {bNext : Equiv.Perm B} {bLeft bRight : B → Region} {ia : P → A} {ib : P → B}
    (hc : ∀ p, IsCrossingCompatible aNext aLeft aRight bNext bLeft bRight (ia p) (ib p))
    (D E : Region → ℤ) :
    ∑ p : P, curveCrossingTerm aNext aLeft aRight D E (ia p) / 4 =
      -∑ p : P, curveCrossingTerm bNext bLeft bRight E D (ib p) / 4 := by
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun p _ ↦ by
    have h := crossingCompatible_curveCrossingTerm_add_eq_zero (hc p) D E; linarith

private theorem sum_zero_curveCrossingTerm_of_compatible {A B P : Type*} [Fintype P]
    {aNext : Equiv.Perm A} {aLeft aRight : A → Region}
    {bNext : Equiv.Perm B} {bLeft bRight : B → Region} {ia : P → A} {ib : P → B}
    (hc : ∀ p, IsCrossingCompatible aNext aLeft aRight bNext bLeft bRight (ia p) (ib p))
    {D E : Region → ℤ} (hb : ∀ q, E (bLeft q) - E (bRight q) = 0) :
    ∑ p : P, curveCrossingTerm aNext aLeft aRight D E (ia p) / 4 = 0 := by
  rw [sum_neg_curveCrossingTerm_of_compatible hc, neg_eq_zero]
  exact sum_eq_zero fun p _ ↦ by
    simp [curveCrossingTerm, hb (bNext.symm (ib p)), hb (ib p)]

private theorem sum_sub_curveCrossingTerm_of_eq_zero {A P : Type*} [Fintype P]
    (aNext : Equiv.Perm A) (aLeft aRight : A → Region) (ia : P → A) {D₁ D₂ : Region → ℤ}
    (ha : ∀ q, D₁ (aLeft q) - D₁ (aRight q) = 0) :
    (∑ p : P, curveCrossingTerm aNext aLeft aRight (D₁ + D₂) (D₁ + D₂) (ia p) / 4) -
      (∑ p : P, curveCrossingTerm aNext aLeft aRight D₂ D₂ (ia p) / 4) =
      ∑ p : P, curveCrossingTerm aNext aLeft aRight D₂ D₁ (ia p) / 4 := by
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  have hin : (D₁ (aLeft (aNext.symm (ia p))) : ℚ) = D₁ (aRight (aNext.symm (ia p))) := by
    exact_mod_cast sub_eq_zero.mp (ha (aNext.symm (ia p)))
  have hout : (D₁ (aLeft (ia p)) : ℚ) = D₁ (aRight (ia p)) := by
    exact_mod_cast sub_eq_zero.mp (ha (ia p))
  dsimp only [curveCrossingTerm]
  simp only [Pi.add_apply, Int.cast_add, Int.cast_sub, hin, hout]; ring

private theorem sum_arcBoundary_mul_cornerSum_eq_sum_curveCrossingTerm {A : Type*} [Fintype A]
    (aNext : Equiv.Perm A) (aLeft aRight : A → Region) (D E : Region → ℤ) :
    (∑ q : A, (((D (aLeft (aNext.symm q)) - D (aRight (aNext.symm q))) -
          (D (aLeft q) - D (aRight q)) : ℤ) : ℚ) *
        ((E (aLeft (aNext.symm q)) : ℚ) + E (aRight (aNext.symm q)) + E (aLeft q) + E (aRight q))) /
        4 =
      ∑ q : A, curveCrossingTerm aNext aLeft aRight D E q / 4 := by
  rw [← sum_div]; congr 1
  have hshift := Equiv.sum_comp aNext.symm fun q : A ↦
    (((D (aLeft q) - D (aRight q) : ℤ) : ℚ) * ((E (aLeft q) : ℚ) + E (aRight q)))
  rw [← sub_eq_zero, ← sum_sub_distrib]
  refine Eq.trans (sum_congr rfl fun q _ ↦
    show _ = 2 * ((((D (aLeft (aNext.symm q)) - D (aRight (aNext.symm q)) : ℤ) : ℚ) *
        ((E (aLeft (aNext.symm q)) : ℚ) + E (aRight (aNext.symm q)))) -
      (((D (aLeft q) - D (aRight q) : ℤ) : ℚ) * ((E (aLeft q) : ℚ) + E (aRight q)))) by
      dsimp only [curveCrossingTerm]; push_cast; ring) ?_
  rw [← mul_sum, sum_sub_distrib, hshift, sub_self, mul_zero]

private theorem sum_alphaArcBoundary_pair [Fintype PointAB] [Fintype PointAC]
    (fAB : PointAB → ℤ) (fAC : PointAC → ℤ) (D E : Region → ℤ)
    (hα : T.alphaArcBoundary (T.alphaBoundary D) = Sum.elim fAB fAC) :
    (∑ p : PointAB, (fAB p : ℚ) * pointMeasureAB T E p) +
      (∑ p : PointAC, (fAC p : ℚ) * pointMeasureAC T E p) =
      (∑ p : PointAB, curveCrossingTerm T.alphaNext T.alphaLeft T.alphaRight D E (.inl p) / 4) +
        ∑ p : PointAC, curveCrossingTerm T.alphaNext T.alphaLeft T.alphaRight D E (.inr p) / 4 := by
  have h := sum_arcBoundary_mul_cornerSum_eq_sum_curveCrossingTerm
    T.alphaNext T.alphaLeft T.alphaRight D E
  simp only [← alphaBoundary_apply, ← alphaArcBoundary_apply, hα, Fintype.sum_sum_type, add_div,
    sum_div, Sum.elim_inl, Sum.elim_inr] at h
  refine Eq.trans ?_ h; congr 1
  · exact sum_congr rfl fun p _ ↦ by rw [pointMeasureAB_apply]; ring
  · exact sum_congr rfl fun p _ ↦ by rw [pointMeasureAC_apply]; ring

private theorem sum_betaArcBoundary_pair [Fintype PointAB] [Fintype PointBC]
    (fAB : PointAB → ℤ) (fBC : PointBC → ℤ) (D E : Region → ℤ)
    (hβ : T.betaArcBoundary (T.betaBoundary D) = Sum.elim fAB fBC) :
    (∑ p : PointAB, (fAB p : ℚ) * pointMeasureAB T E p) +
      (∑ p : PointBC, (fBC p : ℚ) * pointMeasureBC T E p) =
      (∑ p : PointAB, curveCrossingTerm T.betaNext T.betaLeft T.betaRight D E (.inl p) / 4) +
        ∑ p : PointBC, curveCrossingTerm T.betaNext T.betaLeft T.betaRight D E (.inr p) / 4 := by
  have h := sum_arcBoundary_mul_cornerSum_eq_sum_curveCrossingTerm
    T.betaNext T.betaLeft T.betaRight D E
  simp only [← betaBoundary_apply, ← betaArcBoundary_apply, hβ, Fintype.sum_sum_type, add_div,
    sum_div, Sum.elim_inl, Sum.elim_inr] at h
  refine Eq.trans ?_ h; congr 1
  · exact sum_congr rfl fun p _ ↦ by rw [pointMeasureAB_apply_beta]; ring
  · exact sum_congr rfl fun p _ ↦ by rw [pointMeasureBC_apply]; ring

private theorem sum_gammaArcBoundary_pair [Fintype PointBC] [Fintype PointAC]
    (fBC : PointBC → ℤ) (fAC : PointAC → ℤ) (D E : Region → ℤ)
    (hγ : T.gammaArcBoundary (T.gammaBoundary D) = Sum.elim fBC fAC) :
    (∑ p : PointBC, (fBC p : ℚ) * pointMeasureBC T E p) +
      (∑ p : PointAC, (fAC p : ℚ) * pointMeasureAC T E p) =
      (∑ p : PointBC, curveCrossingTerm T.gammaNext T.gammaLeft T.gammaRight D E (.inl p) / 4) +
        ∑ p : PointAC, curveCrossingTerm T.gammaNext T.gammaLeft T.gammaRight D E (.inr p) / 4 := by
  have h := sum_arcBoundary_mul_cornerSum_eq_sum_curveCrossingTerm
    T.gammaNext T.gammaLeft T.gammaRight D E
  simp only [← gammaBoundary_apply, ← gammaArcBoundary_apply, hγ, Fintype.sum_sum_type, add_div,
    sum_div, Sum.elim_inl, Sum.elim_inr] at h
  refine Eq.trans ?_ h; congr 1
  · exact sum_congr rfl fun p _ ↦ by rw [pointMeasureBC_apply_gamma]; ring
  · exact sum_congr rfl fun p _ ↦ by rw [pointMeasureAC_apply_gamma]; ring

/-- Corner-averaged boundary-intersection quadratic form at `α ∩ β` crossings, read along `α`. -/
def boundaryPairingAB [Fintype PointAB] (D : Region → ℤ) : ℚ :=
  ∑ p : PointAB,
    ((T.alphaBoundary D (T.alphaNext.symm (.inl p)) : ℚ) + T.alphaBoundary D (.inl p)) *
      (((D (T.alphaLeft (.inl p)) : ℚ) + D (T.alphaRight (.inl p))) -
        ((D (T.alphaLeft (T.alphaNext.symm (.inl p))) : ℚ) +
          D (T.alphaRight (T.alphaNext.symm (.inl p))))) / 4

/-- Corner-averaged boundary-intersection quadratic form at `β ∩ γ` crossings, read along `β`. -/
def boundaryPairingBC [Fintype PointBC] (D : Region → ℤ) : ℚ :=
  ∑ p : PointBC, ((T.betaBoundary D (T.betaNext.symm (.inr p)) : ℚ) + T.betaBoundary D (.inr p)) *
    (((D (T.betaLeft (.inr p)) : ℚ) + D (T.betaRight (.inr p))) -
      ((D (T.betaLeft (T.betaNext.symm (.inr p))) : ℚ) +
        D (T.betaRight (T.betaNext.symm (.inr p))))) / 4

/-- Corner-averaged boundary-intersection quadratic form at `α ∩ γ` crossings, read along `γ`. -/
def boundaryPairingCA [Fintype PointAC] (D : Region → ℤ) : ℚ :=
  ∑ p : PointAC,
    ((T.gammaBoundary D (T.gammaNext.symm (.inr p)) : ℚ) + T.gammaBoundary D (.inr p)) *
      (((D (T.gammaLeft (.inr p)) : ℚ) + D (T.gammaRight (.inr p))) -
        ((D (T.gammaLeft (T.gammaNext.symm (.inr p))) : ℚ) +
          D (T.gammaRight (T.gammaNext.symm (.inr p))))) / 4

/-- Defining formula for `boundaryPairingAB`. -/
theorem boundaryPairingAB_def [Fintype PointAB] (D : Region → ℤ) :
    boundaryPairingAB T D = ∑ p : PointAB,
      ((T.alphaBoundary D (T.alphaNext.symm (.inl p)) : ℚ) + T.alphaBoundary D (.inl p)) *
        (((D (T.alphaLeft (.inl p)) : ℚ) + D (T.alphaRight (.inl p))) -
          ((D (T.alphaLeft (T.alphaNext.symm (.inl p))) : ℚ) +
            D (T.alphaRight (T.alphaNext.symm (.inl p))))) / 4 := rfl

/-- Defining formula for `boundaryPairingBC`. -/
theorem boundaryPairingBC_def [Fintype PointBC] (D : Region → ℤ) :
    boundaryPairingBC T D = ∑ p : PointBC,
      ((T.betaBoundary D (T.betaNext.symm (.inr p)) : ℚ) + T.betaBoundary D (.inr p)) *
        (((D (T.betaLeft (.inr p)) : ℚ) + D (T.betaRight (.inr p))) -
          ((D (T.betaLeft (T.betaNext.symm (.inr p))) : ℚ) +
            D (T.betaRight (T.betaNext.symm (.inr p))))) / 4 := rfl

/-- Defining formula for `boundaryPairingCA`. -/
theorem boundaryPairingCA_def [Fintype PointAC] (D : Region → ℤ) :
    boundaryPairingCA T D = ∑ p : PointAC,
      ((T.gammaBoundary D (T.gammaNext.symm (.inr p)) : ℚ) + T.gammaBoundary D (.inr p)) *
        (((D (T.gammaLeft (.inr p)) : ℚ) + D (T.gammaRight (.inr p))) -
          ((D (T.gammaLeft (T.gammaNext.symm (.inr p))) : ℚ) +
            D (T.gammaRight (T.gammaNext.symm (.inr p))))) / 4 := rfl

private theorem boundaryPairingAB_eq_sum [Fintype PointAB] (D : Region → ℤ) :
    boundaryPairingAB T D =
      ∑ p : PointAB, curveCrossingTerm T.alphaNext T.alphaLeft T.alphaRight D D (.inl p) / 4 := by
  simp [boundaryPairingAB_def, curveCrossingTerm]

private theorem boundaryPairingBC_eq_sum [Fintype PointBC] (D : Region → ℤ) :
    boundaryPairingBC T D =
      ∑ p : PointBC, curveCrossingTerm T.betaNext T.betaLeft T.betaRight D D (.inr p) / 4 := by
  simp [boundaryPairingBC_def, curveCrossingTerm]

private theorem boundaryPairingCA_eq_sum [Fintype PointAC] (D : Region → ℤ) :
    boundaryPairingCA T D =
      ∑ p : PointAC, curveCrossingTerm T.gammaNext T.gammaLeft T.gammaRight D D (.inr p) / 4 := by
  simp [boundaryPairingCA_def, curveCrossingTerm]

/-- Reading `boundaryPairingAB` along `β` negates its sign by local crossing compatibility. -/
theorem boundaryPairingAB_eq_neg_beta [Fintype PointAB] (D : Region → ℤ) :
    boundaryPairingAB T D = -∑ p : PointAB,
      ((T.betaBoundary D (T.betaNext.symm (.inl p)) : ℚ) + T.betaBoundary D (.inl p)) *
        (((D (T.betaLeft (.inl p)) : ℚ) + D (T.betaRight (.inl p))) -
          ((D (T.betaLeft (T.betaNext.symm (.inl p))) : ℚ) +
            D (T.betaRight (T.betaNext.symm (.inl p))))) / 4 := by
  rw [boundaryPairingAB_eq_sum, sum_neg_curveCrossingTerm_of_compatible T.crossing_alphaBeta]
  simp [curveCrossingTerm]

/-- Reading `boundaryPairingBC` along `γ` negates its sign by local crossing compatibility. -/
theorem boundaryPairingBC_eq_neg_gamma [Fintype PointBC] (D : Region → ℤ) :
    boundaryPairingBC T D = -∑ p : PointBC,
      ((T.gammaBoundary D (T.gammaNext.symm (.inl p)) : ℚ) + T.gammaBoundary D (.inl p)) *
        (((D (T.gammaLeft (.inl p)) : ℚ) + D (T.gammaRight (.inl p))) -
          ((D (T.gammaLeft (T.gammaNext.symm (.inl p))) : ℚ) +
            D (T.gammaRight (T.gammaNext.symm (.inl p))))) / 4 := by
  rw [boundaryPairingBC_eq_sum, sum_neg_curveCrossingTerm_of_compatible T.crossing_betaGamma]
  simp [curveCrossingTerm]

/-- Reading `boundaryPairingCA` along `α` negates its sign by local crossing compatibility. -/
theorem boundaryPairingCA_eq_neg_alpha [Fintype PointAC] (D : Region → ℤ) :
    boundaryPairingCA T D = -∑ p : PointAC,
      ((T.alphaBoundary D (T.alphaNext.symm (.inr p)) : ℚ) + T.alphaBoundary D (.inr p)) *
        (((D (T.alphaLeft (.inr p)) : ℚ) + D (T.alphaRight (.inr p))) -
          ((D (T.alphaLeft (T.alphaNext.symm (.inr p))) : ℚ) +
            D (T.alphaRight (T.alphaNext.symm (.inr p))))) / 4 := by
  rw [boundaryPairingCA_eq_sum, sum_neg_curveCrossingTerm_of_compatible
    (fun p ↦ isCrossingCompatible_symm (T.crossing_alphaGamma p))]
  simp [curveCrossingTerm]

/-- `boundaryPairingAB` vanishes on the zero domain. -/
@[simp] theorem boundaryPairingAB_zero [Fintype PointAB] : boundaryPairingAB T 0 = 0 := by
  simp [boundaryPairingAB_def]

/-- `boundaryPairingBC` vanishes on the zero domain. -/
@[simp] theorem boundaryPairingBC_zero [Fintype PointBC] : boundaryPairingBC T 0 = 0 := by
  simp [boundaryPairingBC_def]

/-- `boundaryPairingCA` vanishes on the zero domain. -/
@[simp] theorem boundaryPairingCA_zero [Fintype PointAC] : boundaryPairingCA T 0 = 0 := by
  simp [boundaryPairingCA_def]

/-- `boundaryPairingAB` vanishes on the constant domain `1`. -/
@[simp] theorem boundaryPairingAB_one [Fintype PointAB] : boundaryPairingAB T 1 = 0 := by
  simp [boundaryPairingAB_def]

/-- `boundaryPairingBC` vanishes on the constant domain `1`. -/
@[simp] theorem boundaryPairingBC_one [Fintype PointBC] : boundaryPairingBC T 1 = 0 := by
  simp [boundaryPairingBC_def]

/-- `boundaryPairingCA` vanishes on the constant domain `1`. -/
@[simp] theorem boundaryPairingCA_one [Fintype PointAC] : boundaryPairingCA T 1 = 0 := by
  simp [boundaryPairingCA_def]

/-- `boundaryPairingAB` is invariant under negating the domain. -/
@[simp] theorem boundaryPairingAB_neg [Fintype PointAB] (D : Region → ℤ) :
    boundaryPairingAB T (-D) = boundaryPairingAB T D := by
  rw [boundaryPairingAB_def, boundaryPairingAB_def]
  exact sum_congr rfl fun p _ ↦ by simp only [map_neg, Pi.neg_apply, Int.cast_neg]; ring

/-- `boundaryPairingBC` is invariant under negating the domain. -/
@[simp] theorem boundaryPairingBC_neg [Fintype PointBC] (D : Region → ℤ) :
    boundaryPairingBC T (-D) = boundaryPairingBC T D := by
  rw [boundaryPairingBC_def, boundaryPairingBC_def]
  exact sum_congr rfl fun p _ ↦ by simp only [map_neg, Pi.neg_apply, Int.cast_neg]; ring

/-- `boundaryPairingCA` is invariant under negating the domain. -/
@[simp] theorem boundaryPairingCA_neg [Fintype PointAC] (D : Region → ℤ) :
    boundaryPairingCA T (-D) = boundaryPairingCA T D := by
  rw [boundaryPairingCA_def, boundaryPairingCA_def]
  exact sum_congr rfl fun p _ ↦ by simp only [map_neg, Pi.neg_apply, Int.cast_neg]; ring

/-- `boundaryPairingAB` is invariant under adding the constant domain `1`. -/
@[simp] theorem boundaryPairingAB_add_one [Fintype PointAB] (D : Region → ℤ) :
    boundaryPairingAB T (D + 1) = boundaryPairingAB T D := by
  rw [boundaryPairingAB_eq_sum, boundaryPairingAB_eq_sum]; exact sum_congr rfl fun p _ ↦ by
    simp only [curveCrossingTerm, Pi.add_apply, Pi.one_apply, Int.cast_sub, Int.cast_add]; ring

/-- `boundaryPairingBC` is invariant under adding the constant domain `1`. -/
@[simp] theorem boundaryPairingBC_add_one [Fintype PointBC] (D : Region → ℤ) :
    boundaryPairingBC T (D + 1) = boundaryPairingBC T D := by
  rw [boundaryPairingBC_eq_sum, boundaryPairingBC_eq_sum]; exact sum_congr rfl fun p _ ↦ by
    simp only [curveCrossingTerm, Pi.add_apply, Pi.one_apply, Int.cast_sub, Int.cast_add]; ring

/-- `boundaryPairingCA` is invariant under adding the constant domain `1`. -/
@[simp] theorem boundaryPairingCA_add_one [Fintype PointAC] (D : Region → ℤ) :
    boundaryPairingCA T (D + 1) = boundaryPairingCA T D := by
  rw [boundaryPairingCA_eq_sum, boundaryPairingCA_eq_sum]; exact sum_congr rfl fun p _ ↦ by
    simp only [curveCrossingTerm, Pi.add_apply, Pi.one_apply, Int.cast_sub, Int.cast_add]; ring

private theorem curveCrossingTerm_div_four_mem_zmultiples {A : Type*} (aNext : Equiv.Perm A)
    (aLeft aRight : A → Region) (D : Region → ℤ) (q : A) :
    curveCrossingTerm aNext aLeft aRight D D q / 4 ∈ AddSubgroup.zmultiples (4⁻¹ : ℚ) :=
  AddSubgroup.mem_zmultiples_iff.mpr
    ⟨((D (aLeft (aNext.symm q)) - D (aRight (aNext.symm q))) + (D (aLeft q) - D (aRight q))) *
      ((D (aLeft q) + D (aRight q)) - (D (aLeft (aNext.symm q)) + D (aRight (aNext.symm q)))),
      by dsimp only [curveCrossingTerm]; rw [zsmul_eq_mul, div_eq_mul_inv]; push_cast; rfl⟩

/-- `boundaryPairingAB D` lies in `(1 / 4) ℤ`. -/
theorem boundaryPairingAB_mem_zmultiples_inv_four [Fintype PointAB] (D : Region → ℤ) :
    boundaryPairingAB T D ∈ AddSubgroup.zmultiples (4⁻¹ : ℚ) := by
  rw [boundaryPairingAB_eq_sum]
  exact sum_mem fun p _ ↦
    curveCrossingTerm_div_four_mem_zmultiples T.alphaNext T.alphaLeft T.alphaRight D (.inl p)

/-- `boundaryPairingBC D` lies in `(1 / 4) ℤ`. -/
theorem boundaryPairingBC_mem_zmultiples_inv_four [Fintype PointBC] (D : Region → ℤ) :
    boundaryPairingBC T D ∈ AddSubgroup.zmultiples (4⁻¹ : ℚ) := by
  rw [boundaryPairingBC_eq_sum]
  exact sum_mem fun p _ ↦
    curveCrossingTerm_div_four_mem_zmultiples T.betaNext T.betaLeft T.betaRight D (.inr p)

/-- `boundaryPairingCA D` lies in `(1 / 4) ℤ`. -/
theorem boundaryPairingCA_mem_zmultiples_inv_four [Fintype PointAC] (D : Region → ℤ) :
    boundaryPairingCA T D ∈ AddSubgroup.zmultiples (4⁻¹ : ℚ) := by
  rw [boundaryPairingCA_eq_sum]
  exact sum_mem fun p _ ↦
    curveCrossingTerm_div_four_mem_zmultiples T.gammaNext T.gammaLeft T.gammaRight D (.inr p)

end BoundaryPairing

section BoundaryPairingDifferences

variable {T}

/-- Summation by parts along `α` for a triangle domain:
`boundaryPairingAB D - boundaryPairingCA D = n_w(D) - n_x(D)`. -/
theorem IsTriangleDomain.boundaryPairingAB_sub_boundaryPairingCA
    [Fintype PointAB] [Fintype PointAC]
    {x : T.alphaBeta.Generator} {y : T.betaGamma.Generator} {w : T.alphaGamma.Generator}
    {D : Region → ℤ} (hD : T.IsTriangleDomain x y w D) :
    boundaryPairingAB T D - boundaryPairingCA T D =
      generatorPointMeasureAC T w D - generatorPointMeasureAB T x D := by
  have hα := sum_alphaArcBoundary_pair T _ _ D D (isTriangleDomain_iff.mp hD).1
  rw [← boundaryPairingAB_eq_sum,
    sum_neg_curveCrossingTerm_of_compatible T.crossing_alphaGamma, ← boundaryPairingCA_eq_sum] at hα
  rw [generatorPointMeasureAC_eq_sum_generatorChain, generatorPointMeasureAB_eq_sum_generatorChain]
  simp only [Pi.neg_apply, Int.cast_neg, neg_mul, sum_neg_distrib] at hα; linarith

/-- Summation by parts along `β` for a triangle domain:
`boundaryPairingBC D - boundaryPairingAB D = n_x(D) - n_y(D)`. -/
theorem IsTriangleDomain.boundaryPairingBC_sub_boundaryPairingAB
    [Fintype PointAB] [Fintype PointBC]
    {x : T.alphaBeta.Generator} {y : T.betaGamma.Generator} {w : T.alphaGamma.Generator}
    {D : Region → ℤ} (hD : T.IsTriangleDomain x y w D) :
    boundaryPairingBC T D - boundaryPairingAB T D =
      generatorPointMeasureAB T x D - generatorPointMeasureBC T y D := by
  have hβ := sum_betaArcBoundary_pair T _ _ D D (isTriangleDomain_iff.mp hD).2.1
  rw [← boundaryPairingBC_eq_sum,
    sum_neg_curveCrossingTerm_of_compatible
      (fun p ↦ isCrossingCompatible_symm (T.crossing_alphaBeta p)),
    ← boundaryPairingAB_eq_sum] at hβ
  rw [generatorPointMeasureAB_eq_sum_generatorChain, generatorPointMeasureBC_eq_sum_generatorChain]
  simp only [Pi.neg_apply, Int.cast_neg, neg_mul, sum_neg_distrib] at hβ; linarith

/-- Summation by parts along `γ` for a triangle domain:
`boundaryPairingCA D - boundaryPairingBC D = n_y(D) - n_w(D)`. -/
theorem IsTriangleDomain.boundaryPairingCA_sub_boundaryPairingBC
    [Fintype PointBC] [Fintype PointAC]
    {x : T.alphaBeta.Generator} {y : T.betaGamma.Generator} {w : T.alphaGamma.Generator}
    {D : Region → ℤ} (hD : T.IsTriangleDomain x y w D) :
    boundaryPairingCA T D - boundaryPairingBC T D =
      generatorPointMeasureBC T y D - generatorPointMeasureAC T w D := by
  have hγ := sum_gammaArcBoundary_pair T _ _ D D (isTriangleDomain_iff.mp hD).2.2
  rw [sum_neg_curveCrossingTerm_of_compatible
      (fun p ↦ isCrossingCompatible_symm (T.crossing_betaGamma p)),
    ← boundaryPairingBC_eq_sum, ← boundaryPairingCA_eq_sum] at hγ
  rw [generatorPointMeasureBC_eq_sum_generatorChain, generatorPointMeasureAC_eq_sum_generatorChain]
  simp only [Pi.neg_apply, Int.cast_neg, neg_mul, sum_neg_distrib] at hγ; linarith

end BoundaryPairingDifferences

section TriangleMaslovIndex

variable [Fintype PointAB] [Fintype PointBC] [Fintype PointAC] [DecidableEq Region]
  [Fintype Region]

/-- **Sarkar's combinatorial Maslov index for Whitney triangles**, written in manifestly
`ℤ/3ℤ`-symmetric form across `(x, y, w)` and `(boundaryPairingAB, boundaryPairingBC,
boundaryPairingCA)`. -/
def triangleMaslovIndex (χ : Region → ℤ) (x : T.alphaBeta.Generator)
    (y : T.betaGamma.Generator) (w : T.alphaGamma.Generator) (D : Region → ℤ) : ℚ :=
  tripleEulerMeasure T χ D +
    (2 / 3 : ℚ) * (generatorPointMeasureAB T x D + generatorPointMeasureBC T y D +
      generatorPointMeasureAC T w D) -
    (1 / 3 : ℚ) * (boundaryPairingAB T D + boundaryPairingBC T D + boundaryPairingCA T D) -
    (n : ℚ) / 2

/-- Defining formula for `triangleMaslovIndex`. -/
theorem triangleMaslovIndex_def (χ : Region → ℤ) (x : T.alphaBeta.Generator)
    (y : T.betaGamma.Generator) (w : T.alphaGamma.Generator) (D : Region → ℤ) :
    triangleMaslovIndex T χ x y w D = tripleEulerMeasure T χ D +
      (2 / 3 : ℚ) * (generatorPointMeasureAB T x D + generatorPointMeasureBC T y D +
        generatorPointMeasureAC T w D) -
      (1 / 3 : ℚ) * (boundaryPairingAB T D + boundaryPairingBC T D + boundaryPairingCA T D) -
      (n : ℚ) / 2 := rfl

/-- On the zero domain, `triangleMaslovIndex` evaluates to `-n / 2`. -/
@[simp] theorem triangleMaslovIndex_zero (χ : Region → ℤ) (x : T.alphaBeta.Generator)
    (y : T.betaGamma.Generator) (w : T.alphaGamma.Generator) :
    triangleMaslovIndex T χ x y w 0 = -(n : ℚ) / 2 := by
  simp [triangleMaslovIndex_def]; ring

/-- Adding `1` shifts `triangleMaslovIndex` by `tripleEulerMeasure χ 1 + 2 * n`. -/
theorem triangleMaslovIndex_add_one (χ : Region → ℤ) (x : T.alphaBeta.Generator)
    (y : T.betaGamma.Generator) (w : T.alphaGamma.Generator) (D : Region → ℤ) :
    triangleMaslovIndex T χ x y w (D + 1) =
      triangleMaslovIndex T χ x y w D + tripleEulerMeasure T χ 1 + 2 * n := by
  simp only [triangleMaslovIndex_def, map_add, generatorPointMeasureAB_one,
    generatorPointMeasureBC_one, generatorPointMeasureAC_one, boundaryPairingAB_add_one,
    boundaryPairingBC_add_one, boundaryPairingCA_add_one]; ring

/-- Under `∑ r, χ r - (#PointAB + #PointBC + #PointAC) = 2 - 2 * n`, adding `1` increases
`triangleMaslovIndex` by `2`. -/
theorem triangleMaslovIndex_add_one_eq_add_two {χ : Region → ℤ}
    (hχ : ∑ r, χ r - (Fintype.card PointAB + Fintype.card PointBC + Fintype.card PointAC : ℤ) =
      2 - 2 * (n : ℤ))
    (x : T.alphaBeta.Generator) (y : T.betaGamma.Generator) (w : T.alphaGamma.Generator)
    (D : Region → ℤ) :
    triangleMaslovIndex T χ x y w (D + 1) = triangleMaslovIndex T χ x y w D + 2 := by
  have hχ' : ∑ r, (χ r : ℚ) -
      (Fintype.card PointAB + Fintype.card PointBC + Fintype.card PointAC) = 2 - 2 * n := by
    exact_mod_cast hχ
  rw [triangleMaslovIndex_add_one, tripleEulerMeasure_one]; linarith

variable {T}

/-- First Sarkar corner formula:
`triangleMaslovIndex χ x y w D = e(D) + n_x(D) + n_y(D) - boundaryPairingCA D - n / 2`. -/
theorem IsTriangleDomain.triangleMaslovIndex_eq_ca
    {x : T.alphaBeta.Generator} {y : T.betaGamma.Generator} {w : T.alphaGamma.Generator}
    {D : Region → ℤ} (hD : T.IsTriangleDomain x y w D) (χ : Region → ℤ) :
    triangleMaslovIndex T χ x y w D = tripleEulerMeasure T χ D + generatorPointMeasureAB T x D +
      generatorPointMeasureBC T y D - boundaryPairingCA T D - (n : ℚ) / 2 := by
  have h1 := IsTriangleDomain.boundaryPairingAB_sub_boundaryPairingCA hD
  have h2 := IsTriangleDomain.boundaryPairingBC_sub_boundaryPairingAB hD
  rw [triangleMaslovIndex_def]; linarith

/-- Second Sarkar corner formula:
`triangleMaslovIndex χ x y w D = e(D) + n_y(D) + n_w(D) - boundaryPairingAB D - n / 2`. -/
theorem IsTriangleDomain.triangleMaslovIndex_eq_ab
    {x : T.alphaBeta.Generator} {y : T.betaGamma.Generator} {w : T.alphaGamma.Generator}
    {D : Region → ℤ} (hD : T.IsTriangleDomain x y w D) (χ : Region → ℤ) :
    triangleMaslovIndex T χ x y w D = tripleEulerMeasure T χ D + generatorPointMeasureBC T y D +
      generatorPointMeasureAC T w D - boundaryPairingAB T D - (n : ℚ) / 2 := by
  have h1 := IsTriangleDomain.boundaryPairingAB_sub_boundaryPairingCA hD
  have h2 := IsTriangleDomain.boundaryPairingBC_sub_boundaryPairingAB hD
  rw [triangleMaslovIndex_def]; linarith

/-- Third Sarkar corner formula:
`triangleMaslovIndex χ x y w D = e(D) + n_w(D) + n_x(D) - boundaryPairingBC D - n / 2`. -/
theorem IsTriangleDomain.triangleMaslovIndex_eq_bc
    {x : T.alphaBeta.Generator} {y : T.betaGamma.Generator} {w : T.alphaGamma.Generator}
    {D : Region → ℤ} (hD : T.IsTriangleDomain x y w D) (χ : Region → ℤ) :
    triangleMaslovIndex T χ x y w D = tripleEulerMeasure T χ D + generatorPointMeasureAC T w D +
      generatorPointMeasureAB T x D - boundaryPairingBC T D - (n : ℚ) / 2 := by
  have h1 := IsTriangleDomain.boundaryPairingAB_sub_boundaryPairingCA hD
  have h2 := IsTriangleDomain.boundaryPairingBC_sub_boundaryPairingAB hD
  rw [triangleMaslovIndex_def]; linarith

/-- On any triangle domain `D`, `triangleMaslovIndex χ x y w D` lies in `(1 / 4) ℤ`. -/
theorem IsTriangleDomain.triangleMaslovIndex_mem_zmultiples_inv_four
    {x : T.alphaBeta.Generator} {y : T.betaGamma.Generator} {w : T.alphaGamma.Generator}
    {D : Region → ℤ} (hD : T.IsTriangleDomain x y w D) (χ : Region → ℤ) :
    triangleMaslovIndex T χ x y w D ∈ AddSubgroup.zmultiples (4⁻¹ : ℚ) := by
  rw [IsTriangleDomain.triangleMaslovIndex_eq_ab hD]
  have hn : ((n : ℚ) / 2) ∈ AddSubgroup.zmultiples (4⁻¹ : ℚ) :=
    AddSubgroup.mem_zmultiples_iff.mpr ⟨2 * (n : ℤ), by rw [zsmul_eq_mul]; push_cast; ring⟩
  exact sub_mem (sub_mem
    (add_mem (add_mem (tripleEulerMeasure_mem_zmultiples_inv_four T χ D)
      (generatorPointMeasureBC_mem_zmultiples_inv_four T y D))
      (generatorPointMeasureAC_mem_zmultiples_inv_four T w D))
    (boundaryPairingAB_mem_zmultiples_inv_four T D)) hn

/-- **Juxtaposition additivity along `(Σ, α, β)`**: splicing a disk domain `D₁` from `x` to `x'`
onto a triangle domain `D₂` at `(x', y, w)` shifts `triangleMaslovIndex` by
`e(D₁) + n_x(D₁) + n_{x'}(D₁)`. -/
theorem IsAlphaBetaDomainBetween.triangleMaslovIndex_add
    {x x' : T.alphaBeta.Generator} {y : T.betaGamma.Generator} {w : T.alphaGamma.Generator}
    {D₁ D₂ : Region → ℤ} (hD₁ : T.IsAlphaBetaDomainBetween x x' D₁)
    (hD₂ : T.IsTriangleDomain x' y w D₂) (χ : Region → ℤ) :
    triangleMaslovIndex T χ x y w (D₁ + D₂) =
      (tripleEulerMeasure T χ D₁ + generatorPointMeasureAB T x D₁ +
        generatorPointMeasureAB T x' D₁) + triangleMaslovIndex T χ x' y w D₂ := by
  obtain ⟨hD₁α, -, hD₁γ⟩ := isAlphaBetaDomainBetween_iff.mp hD₁
  obtain ⟨-, hD₂β, -⟩ := isTriangleDomain_iff.mp hD₂
  rw [IsTriangleDomain.triangleMaslovIndex_eq_ca (hD₁.add_isTriangleDomain hD₂),
    IsTriangleDomain.triangleMaslovIndex_eq_ca hD₂]
  have hCA : boundaryPairingCA T (D₁ + D₂) - boundaryPairingCA T D₂ =
      ∑ p : PointAC, curveCrossingTerm T.gammaNext T.gammaLeft T.gammaRight D₂ D₁ (.inr p) / 4 := by
    rw [boundaryPairingCA_eq_sum, boundaryPairingCA_eq_sum]
    exact sum_sub_curveCrossingTerm_of_eq_zero _ _ _ Sum.inr fun q ↦ by simpa using congrFun hD₁γ q
  have hα := sum_alphaArcBoundary_pair T _ _ D₁ D₂ hD₁α
  have hβ := sum_betaArcBoundary_pair T _ _ D₂ D₁ hD₂β
  rw [sum_neg_curveCrossingTerm_of_compatible T.crossing_alphaGamma, ← hCA] at hα
  rw [sum_neg_curveCrossingTerm_of_compatible
      (fun p ↦ isCrossingCompatible_symm (T.crossing_alphaBeta p)),
    sum_zero_curveCrossingTerm_of_compatible T.crossing_betaGamma
      (fun q ↦ by simpa using congrFun hD₁γ q)] at hβ
  simp only [Pi.sub_apply, Pi.zero_apply, Int.cast_sub, Int.cast_zero, sub_mul, sum_sub_distrib,
    zero_mul, sum_const_zero, add_zero, ← generatorPointMeasureAB_eq_sum_generatorChain] at hα
  simp only [Pi.neg_apply, Int.cast_neg, neg_mul, sum_neg_distrib,
    ← generatorPointMeasureAB_eq_sum_generatorChain,
    ← generatorPointMeasureBC_eq_sum_generatorChain] at hβ
  simp only [map_add]; linarith

/-- **Juxtaposition additivity along `(Σ, β, γ)`**: splicing a disk domain `D₁` from `y` to `y'`
onto a triangle domain `D₂` at `(x, y', w)` shifts `triangleMaslovIndex` by
`e(D₁) + n_y(D₁) + n_{y'}(D₁)`. -/
theorem IsBetaGammaDomainBetween.triangleMaslovIndex_add
    {x : T.alphaBeta.Generator} {y y' : T.betaGamma.Generator} {w : T.alphaGamma.Generator}
    {D₁ D₂ : Region → ℤ} (hD₁ : T.IsBetaGammaDomainBetween y y' D₁)
    (hD₂ : T.IsTriangleDomain x y' w D₂) (χ : Region → ℤ) :
    triangleMaslovIndex T χ x y w (D₁ + D₂) =
      (tripleEulerMeasure T χ D₁ + generatorPointMeasureBC T y D₁ +
        generatorPointMeasureBC T y' D₁) + triangleMaslovIndex T χ x y' w D₂ := by
  obtain ⟨hD₁α, hD₁β, -⟩ := isBetaGammaDomainBetween_iff.mp hD₁
  obtain ⟨-, -, hD₂γ⟩ := isTriangleDomain_iff.mp hD₂
  rw [IsTriangleDomain.triangleMaslovIndex_eq_ab (hD₁.add_isTriangleDomain hD₂),
    IsTriangleDomain.triangleMaslovIndex_eq_ab hD₂]
  have hAB : boundaryPairingAB T (D₁ + D₂) - boundaryPairingAB T D₂ =
      ∑ p : PointAB, curveCrossingTerm T.alphaNext T.alphaLeft T.alphaRight D₂ D₁ (.inl p) / 4 := by
    rw [boundaryPairingAB_eq_sum, boundaryPairingAB_eq_sum]
    exact sum_sub_curveCrossingTerm_of_eq_zero _ _ _ Sum.inl fun q ↦ by simpa using congrFun hD₁α q
  have hβ := sum_betaArcBoundary_pair T _ _ D₁ D₂ hD₁β
  have hγ := sum_gammaArcBoundary_pair T _ _ D₂ D₁ hD₂γ
  rw [sum_neg_curveCrossingTerm_of_compatible
      (fun p ↦ isCrossingCompatible_symm (T.crossing_alphaBeta p)), ← hAB] at hβ
  rw [sum_neg_curveCrossingTerm_of_compatible
      (fun p ↦ isCrossingCompatible_symm (T.crossing_betaGamma p)),
    sum_zero_curveCrossingTerm_of_compatible
      (fun p ↦ isCrossingCompatible_symm (T.crossing_alphaGamma p))
      (fun q ↦ by simpa using congrFun hD₁α q)] at hγ
  simp only [Pi.sub_apply, Pi.zero_apply, Int.cast_sub, Int.cast_zero, sub_mul, sum_sub_distrib,
    zero_mul, sum_const_zero, zero_add, ← generatorPointMeasureBC_eq_sum_generatorChain] at hβ
  simp only [Pi.neg_apply, Int.cast_neg, neg_mul, sum_neg_distrib,
    ← generatorPointMeasureBC_eq_sum_generatorChain,
    ← generatorPointMeasureAC_eq_sum_generatorChain] at hγ
  simp only [map_add]; linarith

/-- **Juxtaposition additivity along `(Σ, α, γ)`**: splicing a disk domain `D₁` from `w` to `w'`
onto a triangle domain `D₂` at `(x, y, w)` shifts `triangleMaslovIndex` by
`e(D₁) + n_w(D₁) + n_{w'}(D₁)`. -/
theorem IsTriangleDomain.triangleMaslovIndex_add_isAlphaGammaDomainBetween
    {x : T.alphaBeta.Generator} {y : T.betaGamma.Generator} {w w' : T.alphaGamma.Generator}
    {D₂ D₁ : Region → ℤ} (hD₂ : T.IsTriangleDomain x y w D₂)
    (hD₁ : T.IsAlphaGammaDomainBetween w w' D₁) (χ : Region → ℤ) :
    triangleMaslovIndex T χ x y w' (D₂ + D₁) =
      triangleMaslovIndex T χ x y w D₂ +
        (tripleEulerMeasure T χ D₁ + generatorPointMeasureAC T w D₁ +
          generatorPointMeasureAC T w' D₁) := by
  obtain ⟨-, hD₁β, hD₁γ⟩ := isAlphaGammaDomainBetween_iff.mp hD₁
  obtain ⟨hD₂α, -, -⟩ := isTriangleDomain_iff.mp hD₂
  rw [IsTriangleDomain.triangleMaslovIndex_eq_bc (hD₂.add_isAlphaGammaDomainBetween hD₁),
    IsTriangleDomain.triangleMaslovIndex_eq_bc hD₂]
  have hBC : boundaryPairingBC T (D₂ + D₁) - boundaryPairingBC T D₂ =
      ∑ p : PointBC, curveCrossingTerm T.betaNext T.betaLeft T.betaRight D₂ D₁ (.inr p) / 4 := by
    rw [add_comm D₂ D₁, boundaryPairingBC_eq_sum, boundaryPairingBC_eq_sum]
    exact sum_sub_curveCrossingTerm_of_eq_zero _ _ _ Sum.inr fun q ↦ by simpa using congrFun hD₁β q
  have hγ := sum_gammaArcBoundary_pair T _ _ D₁ D₂ hD₁γ
  have hα := sum_alphaArcBoundary_pair T _ _ D₂ D₁ hD₂α
  rw [sum_neg_curveCrossingTerm_of_compatible
      (fun p ↦ isCrossingCompatible_symm (T.crossing_betaGamma p)), ← hBC] at hγ
  rw [sum_zero_curveCrossingTerm_of_compatible T.crossing_alphaBeta
      (fun q ↦ by simpa using congrFun hD₁β q),
    sum_neg_curveCrossingTerm_of_compatible T.crossing_alphaGamma] at hα
  simp only [Pi.sub_apply, Pi.zero_apply, Int.cast_sub, Int.cast_zero, sub_mul, sum_sub_distrib,
    zero_mul, sum_const_zero, zero_add, ← generatorPointMeasureAC_eq_sum_generatorChain] at hγ
  simp only [Pi.neg_apply, Int.cast_neg, neg_mul, sum_neg_distrib,
    ← generatorPointMeasureAB_eq_sum_generatorChain,
    ← generatorPointMeasureAC_eq_sum_generatorChain] at hα
  simp only [map_add]; linarith

@[inherit_doc IsTriangleDomain.triangleMaslovIndex_add_isAlphaGammaDomainBetween]
private abbrev triangleMaslovIndex_add_alphaGamma :=
  @IsTriangleDomain.triangleMaslovIndex_add_isAlphaGammaDomainBetween

end TriangleMaslovIndex

end BoundaryPairingAndMaslov

end HeegaardTripleRegionSystem

namespace TauCeti.HeegaardTripleRegionSystem

universe u₁ u₂ u₃ v w

section CompatBoundaryPairingAndMaslov

variable {n : ℕ} {PointAB : Type u₁} {PointBC : Type u₂} {PointAC : Type u₃} {Region : Type v}
  {Basepoint : Type w}
  (T : TauCeti.HeegaardTripleRegionSystem n PointAB PointBC PointAC Region Basepoint)

section CompatBoundaryPairing

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.boundaryPairingAB]
abbrev boundaryPairingAB [Fintype PointAB] (D : Region → ℤ) : ℚ :=
  _root_.HeegaardTripleRegionSystem.boundaryPairingAB T D

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.boundaryPairingBC]
abbrev boundaryPairingBC [Fintype PointBC] (D : Region → ℤ) : ℚ :=
  _root_.HeegaardTripleRegionSystem.boundaryPairingBC T D

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.boundaryPairingCA]
abbrev boundaryPairingCA [Fintype PointAC] (D : Region → ℤ) : ℚ :=
  _root_.HeegaardTripleRegionSystem.boundaryPairingCA T D

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.boundaryPairingAB_def]
theorem boundaryPairingAB_def [Fintype PointAB] (D : Region → ℤ) :
    T.boundaryPairingAB D = ∑ p : PointAB,
      ((T.alphaBoundary D (T.alphaNext.symm (.inl p)) : ℚ) + T.alphaBoundary D (.inl p)) *
        (((D (T.alphaLeft (.inl p)) : ℚ) + D (T.alphaRight (.inl p))) -
          ((D (T.alphaLeft (T.alphaNext.symm (.inl p))) : ℚ) +
            D (T.alphaRight (T.alphaNext.symm (.inl p))))) / 4 :=
  _root_.HeegaardTripleRegionSystem.boundaryPairingAB_def T D

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.boundaryPairingBC_def]
theorem boundaryPairingBC_def [Fintype PointBC] (D : Region → ℤ) :
    T.boundaryPairingBC D = ∑ p : PointBC,
      ((T.betaBoundary D (T.betaNext.symm (.inr p)) : ℚ) + T.betaBoundary D (.inr p)) *
        (((D (T.betaLeft (.inr p)) : ℚ) + D (T.betaRight (.inr p))) -
          ((D (T.betaLeft (T.betaNext.symm (.inr p))) : ℚ) +
            D (T.betaRight (T.betaNext.symm (.inr p))))) / 4 :=
  _root_.HeegaardTripleRegionSystem.boundaryPairingBC_def T D

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.boundaryPairingCA_def]
theorem boundaryPairingCA_def [Fintype PointAC] (D : Region → ℤ) :
    T.boundaryPairingCA D = ∑ p : PointAC,
      ((T.gammaBoundary D (T.gammaNext.symm (.inr p)) : ℚ) + T.gammaBoundary D (.inr p)) *
        (((D (T.gammaLeft (.inr p)) : ℚ) + D (T.gammaRight (.inr p))) -
          ((D (T.gammaLeft (T.gammaNext.symm (.inr p))) : ℚ) +
            D (T.gammaRight (T.gammaNext.symm (.inr p))))) / 4 :=
  _root_.HeegaardTripleRegionSystem.boundaryPairingCA_def T D

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.boundaryPairingAB_eq_neg_beta]
theorem boundaryPairingAB_eq_neg_beta [Fintype PointAB] (D : Region → ℤ) :
    T.boundaryPairingAB D = -∑ p : PointAB,
      ((T.betaBoundary D (T.betaNext.symm (.inl p)) : ℚ) + T.betaBoundary D (.inl p)) *
        (((D (T.betaLeft (.inl p)) : ℚ) + D (T.betaRight (.inl p))) -
          ((D (T.betaLeft (T.betaNext.symm (.inl p))) : ℚ) +
            D (T.betaRight (T.betaNext.symm (.inl p))))) / 4 :=
  _root_.HeegaardTripleRegionSystem.boundaryPairingAB_eq_neg_beta T D

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.boundaryPairingBC_eq_neg_gamma]
theorem boundaryPairingBC_eq_neg_gamma [Fintype PointBC] (D : Region → ℤ) :
    T.boundaryPairingBC D = -∑ p : PointBC,
      ((T.gammaBoundary D (T.gammaNext.symm (.inl p)) : ℚ) + T.gammaBoundary D (.inl p)) *
        (((D (T.gammaLeft (.inl p)) : ℚ) + D (T.gammaRight (.inl p))) -
          ((D (T.gammaLeft (T.gammaNext.symm (.inl p))) : ℚ) +
            D (T.gammaRight (T.gammaNext.symm (.inl p))))) / 4 :=
  _root_.HeegaardTripleRegionSystem.boundaryPairingBC_eq_neg_gamma T D

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.boundaryPairingCA_eq_neg_alpha]
theorem boundaryPairingCA_eq_neg_alpha [Fintype PointAC] (D : Region → ℤ) :
    T.boundaryPairingCA D = -∑ p : PointAC,
      ((T.alphaBoundary D (T.alphaNext.symm (.inr p)) : ℚ) + T.alphaBoundary D (.inr p)) *
        (((D (T.alphaLeft (.inr p)) : ℚ) + D (T.alphaRight (.inr p))) -
          ((D (T.alphaLeft (T.alphaNext.symm (.inr p))) : ℚ) +
            D (T.alphaRight (T.alphaNext.symm (.inr p))))) / 4 :=
  _root_.HeegaardTripleRegionSystem.boundaryPairingCA_eq_neg_alpha T D

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.boundaryPairingAB_zero]
theorem boundaryPairingAB_zero [Fintype PointAB] : T.boundaryPairingAB 0 = 0 :=
  _root_.HeegaardTripleRegionSystem.boundaryPairingAB_zero T

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.boundaryPairingBC_zero]
theorem boundaryPairingBC_zero [Fintype PointBC] : T.boundaryPairingBC 0 = 0 :=
  _root_.HeegaardTripleRegionSystem.boundaryPairingBC_zero T

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.boundaryPairingCA_zero]
theorem boundaryPairingCA_zero [Fintype PointAC] : T.boundaryPairingCA 0 = 0 :=
  _root_.HeegaardTripleRegionSystem.boundaryPairingCA_zero T

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.boundaryPairingAB_one]
theorem boundaryPairingAB_one [Fintype PointAB] : T.boundaryPairingAB 1 = 0 :=
  _root_.HeegaardTripleRegionSystem.boundaryPairingAB_one T

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.boundaryPairingBC_one]
theorem boundaryPairingBC_one [Fintype PointBC] : T.boundaryPairingBC 1 = 0 :=
  _root_.HeegaardTripleRegionSystem.boundaryPairingBC_one T

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.boundaryPairingCA_one]
theorem boundaryPairingCA_one [Fintype PointAC] : T.boundaryPairingCA 1 = 0 :=
  _root_.HeegaardTripleRegionSystem.boundaryPairingCA_one T

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.boundaryPairingAB_neg]
theorem boundaryPairingAB_neg [Fintype PointAB] (D : Region → ℤ) :
    T.boundaryPairingAB (-D) = T.boundaryPairingAB D :=
  _root_.HeegaardTripleRegionSystem.boundaryPairingAB_neg T D

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.boundaryPairingBC_neg]
theorem boundaryPairingBC_neg [Fintype PointBC] (D : Region → ℤ) :
    T.boundaryPairingBC (-D) = T.boundaryPairingBC D :=
  _root_.HeegaardTripleRegionSystem.boundaryPairingBC_neg T D

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.boundaryPairingCA_neg]
theorem boundaryPairingCA_neg [Fintype PointAC] (D : Region → ℤ) :
    T.boundaryPairingCA (-D) = T.boundaryPairingCA D :=
  _root_.HeegaardTripleRegionSystem.boundaryPairingCA_neg T D

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.boundaryPairingAB_add_one]
theorem boundaryPairingAB_add_one [Fintype PointAB] (D : Region → ℤ) :
    T.boundaryPairingAB (D + 1) = T.boundaryPairingAB D :=
  _root_.HeegaardTripleRegionSystem.boundaryPairingAB_add_one T D

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.boundaryPairingBC_add_one]
theorem boundaryPairingBC_add_one [Fintype PointBC] (D : Region → ℤ) :
    T.boundaryPairingBC (D + 1) = T.boundaryPairingBC D :=
  _root_.HeegaardTripleRegionSystem.boundaryPairingBC_add_one T D

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.boundaryPairingCA_add_one]
theorem boundaryPairingCA_add_one [Fintype PointAC] (D : Region → ℤ) :
    T.boundaryPairingCA (D + 1) = T.boundaryPairingCA D :=
  _root_.HeegaardTripleRegionSystem.boundaryPairingCA_add_one T D

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.boundaryPairingAB_mem_zmultiples_inv_four]
theorem boundaryPairingAB_mem_zmultiples_inv_four [Fintype PointAB] (D : Region → ℤ) :
    T.boundaryPairingAB D ∈ AddSubgroup.zmultiples (4⁻¹ : ℚ) :=
  _root_.HeegaardTripleRegionSystem.boundaryPairingAB_mem_zmultiples_inv_four T D

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.boundaryPairingBC_mem_zmultiples_inv_four]
theorem boundaryPairingBC_mem_zmultiples_inv_four [Fintype PointBC] (D : Region → ℤ) :
    T.boundaryPairingBC D ∈ AddSubgroup.zmultiples (4⁻¹ : ℚ) :=
  _root_.HeegaardTripleRegionSystem.boundaryPairingBC_mem_zmultiples_inv_four T D

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.boundaryPairingCA_mem_zmultiples_inv_four]
theorem boundaryPairingCA_mem_zmultiples_inv_four [Fintype PointAC] (D : Region → ℤ) :
    T.boundaryPairingCA D ∈ AddSubgroup.zmultiples (4⁻¹ : ℚ) :=
  _root_.HeegaardTripleRegionSystem.boundaryPairingCA_mem_zmultiples_inv_four T D

end CompatBoundaryPairing

section CompatBoundaryPairingDifferences

variable {T}

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc
  _root_.HeegaardTripleRegionSystem.IsTriangleDomain.boundaryPairingAB_sub_boundaryPairingCA]
theorem IsTriangleDomain.boundaryPairingAB_sub_boundaryPairingCA
    [Fintype PointAB] [Fintype PointAC]
    {x : T.alphaBeta.Generator} {y : T.betaGamma.Generator} {w : T.alphaGamma.Generator}
    {D : Region → ℤ} (hD : T.IsTriangleDomain x y w D) :
    T.boundaryPairingAB D - T.boundaryPairingCA D =
      T.generatorPointMeasureAC w D - T.generatorPointMeasureAB x D :=
  _root_.HeegaardTripleRegionSystem.IsTriangleDomain.boundaryPairingAB_sub_boundaryPairingCA hD

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc
  _root_.HeegaardTripleRegionSystem.IsTriangleDomain.boundaryPairingBC_sub_boundaryPairingAB]
theorem IsTriangleDomain.boundaryPairingBC_sub_boundaryPairingAB
    [Fintype PointAB] [Fintype PointBC]
    {x : T.alphaBeta.Generator} {y : T.betaGamma.Generator} {w : T.alphaGamma.Generator}
    {D : Region → ℤ} (hD : T.IsTriangleDomain x y w D) :
    T.boundaryPairingBC D - T.boundaryPairingAB D =
      T.generatorPointMeasureAB x D - T.generatorPointMeasureBC y D :=
  _root_.HeegaardTripleRegionSystem.IsTriangleDomain.boundaryPairingBC_sub_boundaryPairingAB hD

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc
  _root_.HeegaardTripleRegionSystem.IsTriangleDomain.boundaryPairingCA_sub_boundaryPairingBC]
theorem IsTriangleDomain.boundaryPairingCA_sub_boundaryPairingBC
    [Fintype PointBC] [Fintype PointAC]
    {x : T.alphaBeta.Generator} {y : T.betaGamma.Generator} {w : T.alphaGamma.Generator}
    {D : Region → ℤ} (hD : T.IsTriangleDomain x y w D) :
    T.boundaryPairingCA D - T.boundaryPairingBC D =
      T.generatorPointMeasureBC y D - T.generatorPointMeasureAC w D :=
  _root_.HeegaardTripleRegionSystem.IsTriangleDomain.boundaryPairingCA_sub_boundaryPairingBC hD

end CompatBoundaryPairingDifferences

section CompatTriangleMaslovIndex

variable [Fintype PointAB] [Fintype PointBC] [Fintype PointAC] [DecidableEq Region]
  [Fintype Region]

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.triangleMaslovIndex]
abbrev triangleMaslovIndex (χ : Region → ℤ) (x : T.alphaBeta.Generator)
    (y : T.betaGamma.Generator) (w : T.alphaGamma.Generator) (D : Region → ℤ) : ℚ :=
  _root_.HeegaardTripleRegionSystem.triangleMaslovIndex T χ x y w D

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.triangleMaslovIndex_def]
theorem triangleMaslovIndex_def (χ : Region → ℤ) (x : T.alphaBeta.Generator)
    (y : T.betaGamma.Generator) (w : T.alphaGamma.Generator) (D : Region → ℤ) :
    T.triangleMaslovIndex χ x y w D = T.tripleEulerMeasure χ D +
      (2 / 3 : ℚ) * (T.generatorPointMeasureAB x D + T.generatorPointMeasureBC y D +
        T.generatorPointMeasureAC w D) -
      (1 / 3 : ℚ) * (T.boundaryPairingAB D + T.boundaryPairingBC D + T.boundaryPairingCA D) -
      (n : ℚ) / 2 :=
  _root_.HeegaardTripleRegionSystem.triangleMaslovIndex_def T χ x y w D

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.triangleMaslovIndex_zero]
theorem triangleMaslovIndex_zero (χ : Region → ℤ) (x : T.alphaBeta.Generator)
    (y : T.betaGamma.Generator) (w : T.alphaGamma.Generator) :
    T.triangleMaslovIndex χ x y w 0 = -(n : ℚ) / 2 :=
  _root_.HeegaardTripleRegionSystem.triangleMaslovIndex_zero T χ x y w

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.triangleMaslovIndex_add_one]
theorem triangleMaslovIndex_add_one (χ : Region → ℤ) (x : T.alphaBeta.Generator)
    (y : T.betaGamma.Generator) (w : T.alphaGamma.Generator) (D : Region → ℤ) :
    T.triangleMaslovIndex χ x y w (D + 1) =
      T.triangleMaslovIndex χ x y w D + T.tripleEulerMeasure χ 1 + 2 * n :=
  _root_.HeegaardTripleRegionSystem.triangleMaslovIndex_add_one T χ x y w D

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.triangleMaslovIndex_add_one_eq_add_two]
theorem triangleMaslovIndex_add_one_eq_add_two {χ : Region → ℤ}
    (hχ : ∑ r, χ r - (Fintype.card PointAB + Fintype.card PointBC + Fintype.card PointAC : ℤ) =
      2 - 2 * (n : ℤ))
    (x : T.alphaBeta.Generator) (y : T.betaGamma.Generator) (w : T.alphaGamma.Generator)
    (D : Region → ℤ) :
    T.triangleMaslovIndex χ x y w (D + 1) = T.triangleMaslovIndex χ x y w D + 2 :=
  _root_.HeegaardTripleRegionSystem.triangleMaslovIndex_add_one_eq_add_two T hχ x y w D

variable {T}

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.IsTriangleDomain.triangleMaslovIndex_eq_ca]
theorem IsTriangleDomain.triangleMaslovIndex_eq_ca
    {x : T.alphaBeta.Generator} {y : T.betaGamma.Generator} {w : T.alphaGamma.Generator}
    {D : Region → ℤ} (hD : T.IsTriangleDomain x y w D) (χ : Region → ℤ) :
    T.triangleMaslovIndex χ x y w D = T.tripleEulerMeasure χ D + T.generatorPointMeasureAB x D +
      T.generatorPointMeasureBC y D - T.boundaryPairingCA D - (n : ℚ) / 2 :=
  _root_.HeegaardTripleRegionSystem.IsTriangleDomain.triangleMaslovIndex_eq_ca hD χ

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.IsTriangleDomain.triangleMaslovIndex_eq_ab]
theorem IsTriangleDomain.triangleMaslovIndex_eq_ab
    {x : T.alphaBeta.Generator} {y : T.betaGamma.Generator} {w : T.alphaGamma.Generator}
    {D : Region → ℤ} (hD : T.IsTriangleDomain x y w D) (χ : Region → ℤ) :
    T.triangleMaslovIndex χ x y w D = T.tripleEulerMeasure χ D + T.generatorPointMeasureBC y D +
      T.generatorPointMeasureAC w D - T.boundaryPairingAB D - (n : ℚ) / 2 :=
  _root_.HeegaardTripleRegionSystem.IsTriangleDomain.triangleMaslovIndex_eq_ab hD χ

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.IsTriangleDomain.triangleMaslovIndex_eq_bc]
theorem IsTriangleDomain.triangleMaslovIndex_eq_bc
    {x : T.alphaBeta.Generator} {y : T.betaGamma.Generator} {w : T.alphaGamma.Generator}
    {D : Region → ℤ} (hD : T.IsTriangleDomain x y w D) (χ : Region → ℤ) :
    T.triangleMaslovIndex χ x y w D = T.tripleEulerMeasure χ D + T.generatorPointMeasureAC w D +
      T.generatorPointMeasureAB x D - T.boundaryPairingBC D - (n : ℚ) / 2 :=
  _root_.HeegaardTripleRegionSystem.IsTriangleDomain.triangleMaslovIndex_eq_bc hD χ

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc
  _root_.HeegaardTripleRegionSystem.IsTriangleDomain.triangleMaslovIndex_mem_zmultiples_inv_four]
theorem IsTriangleDomain.triangleMaslovIndex_mem_zmultiples_inv_four
    {x : T.alphaBeta.Generator} {y : T.betaGamma.Generator} {w : T.alphaGamma.Generator}
    {D : Region → ℤ} (hD : T.IsTriangleDomain x y w D) (χ : Region → ℤ) :
    T.triangleMaslovIndex χ x y w D ∈ AddSubgroup.zmultiples (4⁻¹ : ℚ) :=
  _root_.HeegaardTripleRegionSystem.IsTriangleDomain.triangleMaslovIndex_mem_zmultiples_inv_four
    hD χ

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.IsAlphaBetaDomainBetween.triangleMaslovIndex_add]
theorem IsAlphaBetaDomainBetween.triangleMaslovIndex_add
    {x x' : T.alphaBeta.Generator} {y : T.betaGamma.Generator} {w : T.alphaGamma.Generator}
    {D₁ D₂ : Region → ℤ} (hD₁ : T.IsAlphaBetaDomainBetween x x' D₁)
    (hD₂ : T.IsTriangleDomain x' y w D₂) (χ : Region → ℤ) :
    T.triangleMaslovIndex χ x y w (D₁ + D₂) =
      (T.tripleEulerMeasure χ D₁ + T.generatorPointMeasureAB x D₁ +
        T.generatorPointMeasureAB x' D₁) + T.triangleMaslovIndex χ x' y w D₂ :=
  _root_.HeegaardTripleRegionSystem.IsAlphaBetaDomainBetween.triangleMaslovIndex_add hD₁ hD₂ χ

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.IsBetaGammaDomainBetween.triangleMaslovIndex_add]
theorem IsBetaGammaDomainBetween.triangleMaslovIndex_add
    {x : T.alphaBeta.Generator} {y y' : T.betaGamma.Generator} {w : T.alphaGamma.Generator}
    {D₁ D₂ : Region → ℤ} (hD₁ : T.IsBetaGammaDomainBetween y y' D₁)
    (hD₂ : T.IsTriangleDomain x y' w D₂) (χ : Region → ℤ) :
    T.triangleMaslovIndex χ x y w (D₁ + D₂) =
      (T.tripleEulerMeasure χ D₁ + T.generatorPointMeasureBC y D₁ +
        T.generatorPointMeasureBC y' D₁) + T.triangleMaslovIndex χ x y' w D₂ :=
  _root_.HeegaardTripleRegionSystem.IsBetaGammaDomainBetween.triangleMaslovIndex_add hD₁ hD₂ χ

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.triangleMaslovIndex_add_alphaGamma]
theorem IsTriangleDomain.triangleMaslovIndex_add_isAlphaGammaDomainBetween
    {x : T.alphaBeta.Generator} {y : T.betaGamma.Generator} {w w' : T.alphaGamma.Generator}
    {D₂ D₁ : Region → ℤ} (hD₂ : T.IsTriangleDomain x y w D₂)
    (hD₁ : T.IsAlphaGammaDomainBetween w w' D₁) (χ : Region → ℤ) :
    T.triangleMaslovIndex χ x y w' (D₂ + D₁) =
      T.triangleMaslovIndex χ x y w D₂ +
        (T.tripleEulerMeasure χ D₁ + T.generatorPointMeasureAC w D₁ +
          T.generatorPointMeasureAC w' D₁) :=
  _root_.HeegaardTripleRegionSystem.triangleMaslovIndex_add_alphaGamma hD₂ hD₁ χ

end CompatTriangleMaslovIndex

end CompatBoundaryPairingAndMaslov

end TauCeti.HeegaardTripleRegionSystem
