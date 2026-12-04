/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.BilinearForm.Metabolic
public import PaperLib.LinearAlgebra.QuadraticForm.Signature

/-!
# Definite Quadratic and Bilinear Forms, Signature Characterization, and Anisotropy

This module characterizes definiteness (`Q.PosDef ∨ (-Q).PosDef`) of finite-dimensional quadratic
and bilinear forms over linearly ordered fields via their positive and negative indices of inertia
(`sigPos`, `sigNeg`), and establishes anisotropy and the exclusion of nontrivial self-orthogonal
submodules, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `QuadraticMap.IsDefinite`: definiteness predicate `Q.PosDef ∨ (-Q).PosDef` for a quadratic map
  valued in a partially ordered module.
* `LinearMap.BilinForm.dotProductFinTwoRat`, `LinearMap.BilinForm.hyperbolicFinTwoRat`: standard
  Euclidean and symmetric hyperbolic bilinear forms on `Fin 2 → ℚ`.

## Main results

* `QuadraticMap.isDefinite_neg_iff`, `QuadraticMap.PosDef.isDefinite`,
  `QuadraticMap.IsDefinite.comp`, `QuadraticMap.IsometryEquiv.isDefinite_iff`,
  `QuadraticMap.IsDefinite.anisotropic`: negation and isometry invariance, injective pullback, and
  anisotropy of definite quadratic maps.
* `QuadraticForm.isDefinite_iff_sigPos_eq_zero_or_sigNeg_eq_zero_of_radical_eq_bot`,
  `QuadraticForm.isDefinite_iff_sigPos_eq_zero_or_sigNeg_eq_zero_of_nondegenerate`,
  `QuadraticForm.isDefinite_iff_natAbs_sigPos_sub_sigNeg_eq_finrank`,
  `LinearMap.BilinForm.isDefinite_toQuadraticMap_iff_natAbs_sigPos_sub_sigNeg_eq_finrank`:
  characterization of definiteness by `|(sigPos Q : ℤ) - sigNeg Q| = Module.finrank 𝕜 V` without
  prior nondegeneracy assumptions.
* `LinearMap.BilinForm.isAnisotropic_of_isDefinite`,
  `LinearMap.BilinForm.eq_bot_of_isAnisotropic_of_le_orthogonal`,
  `LinearMap.BilinForm.eq_bot_of_isDefinite_of_le_orthogonal`,
  `LinearMap.BilinForm.eq_bot_of_le_orthogonal_of_natAbs_sigPos_sub_sigNeg_eq_finrank`: exclusion
  of nonzero self-orthogonal submodules (`W ≤ B.orthogonal W → W = ⊥`).
* `LinearMap.BilinForm.isDefinite_dotProduct_finTwo_rat`,
  `LinearMap.BilinForm.isDefinite_neg_dotProduct_finTwo_rat`,
  `LinearMap.BilinForm.not_isDefinite_hyperbolicFinTwo_rat`: positive-definite, negative-definite,
  and indefinite sharpness witnesses on `Fin 2 → ℚ`.

## References

* N. Bourbaki, *Algèbre. Chapitre IX: Formes sesquilinéaires et formes quadratiques*, Springer,
  2007, `ISBN 978-3-540-35338-6`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  `doi:10.1017/cbo9781139020411`.
* T. Y. Lam, *Introduction to Quadratic Forms over Fields*, Graduate Studies in Mathematics 67,
  American Mathematical Society, 2004, `doi:10.1090/gsm/067`.
* J. Milnor and D. Husemoller, *Symmetric Bilinear Forms*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete 73, Springer, 1973, `doi:10.1007/978-3-642-88330-9`.
-/

public section

namespace QuadraticMap

section General

variable {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [PartialOrder N] [Module R N] [AddCommGroup P] [Module R P]

/-- A quadratic map `Q` is **definite** if either `Q` or `-Q` is positive definite. -/
@[expose]
def IsDefinite (Q : QuadraticMap R M N) : Prop :=
  Q.PosDef ∨ (-Q).PosDef

/-- Definitional unfolding of `QuadraticMap.IsDefinite`. -/
theorem isDefinite_def (Q : QuadraticMap R M N) :
    IsDefinite Q = (Q.PosDef ∨ (-Q).PosDef) := rfl

/-- Characterization of `QuadraticMap.IsDefinite` as `Q.PosDef ∨ (-Q).PosDef`. -/
@[grind =]
theorem isDefinite_iff {Q : QuadraticMap R M N} :
    IsDefinite Q ↔ Q.PosDef ∨ (-Q).PosDef := Iff.rfl

/-- Negation preserves and reflects definiteness of a quadratic map. -/
@[simp]
theorem isDefinite_neg_iff (Q : QuadraticMap R M N) :
    IsDefinite (-Q) ↔ IsDefinite Q := by
  simp only [isDefinite_iff, neg_neg, or_comm]

/-- A positive definite quadratic map is definite. -/
theorem PosDef.isDefinite {Q : QuadraticMap R M N} (hQ : Q.PosDef) : IsDefinite Q :=
  .inl hQ

/-- An injective pullback preserves definiteness of a quadratic map. -/
theorem IsDefinite.comp {Q : QuadraticMap R M N} (hQ : IsDefinite Q)
    (f : P →ₗ[R] M) (hf : Function.Injective f) : IsDefinite (Q.comp f) := by
  rcases hQ with hpos | hneg
  · exact .inl (hpos.comp f hf)
  · refine .inr ?_
    change ((-Q).comp f).PosDef
    exact hneg.comp f hf

/-- Every isometric equivalence preserves definiteness of quadratic maps. -/
theorem IsometryEquiv.isDefinite_iff {Q₁ : QuadraticMap R M N} {Q₂ : QuadraticMap R P N}
    (e : Q₁.IsometryEquiv Q₂) : IsDefinite Q₁ ↔ IsDefinite Q₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have heq : Q₂ = Q₁.comp (e.symm : P →ₗ[R] M) := by
      ext x
      simp
    rw [heq]
    exact h.comp _ e.symm.injective
  · have heq : Q₁ = Q₂.comp (e : M →ₗ[R] P) := by
      ext x
      simp
    rw [heq]
    exact h.comp _ e.injective

/-- Every definite quadratic map is anisotropic (`Q x = 0 → x = 0`). -/
theorem IsDefinite.anisotropic {Q : QuadraticMap R M N} (hQ : IsDefinite Q) :
    Q.Anisotropic := by
  intro x hx
  by_contra hx0
  rcases hQ with hpos | hneg
  · have hlt := hpos x hx0
    rw [hx] at hlt
    exact lt_irrefl 0 hlt
  · have hlt := hneg x hx0
    change 0 < -Q x at hlt
    rw [hx, neg_zero] at hlt
    exact lt_irrefl 0 hlt

end General

end QuadraticMap

namespace QuadraticForm

section OrderedField

variable {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]

/-- A quadratic form with trivial radical over a linearly ordered field is definite iff one of
its inertia indices vanishes. -/
theorem isDefinite_iff_sigPos_eq_zero_or_sigNeg_eq_zero_of_radical_eq_bot
    {Q : QuadraticForm 𝕜 V} (hrad : Q.radical = ⊥) :
    QuadraticMap.IsDefinite Q ↔ sigPos Q = 0 ∨ sigNeg Q = 0 := by
  constructor
  · rintro (hpos | hneg)
    · right
      exact (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Q).mp hpos |>.1
    · left
      rw [← sigNeg_neg]
      exact (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot (-Q)).mp hneg |>.1
  · rintro (hp | hn)
    · right
      rw [QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot, sigNeg_neg,
        QuadraticMap.radical_neg]
      exact ⟨hp, hrad⟩
    · left
      rw [QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot]
      exact ⟨hn, hrad⟩

/-- A nondegenerate quadratic form over a linearly ordered field is definite iff one of its
inertia indices vanishes. -/
theorem isDefinite_iff_sigPos_eq_zero_or_sigNeg_eq_zero_of_nondegenerate
    {Q : QuadraticForm 𝕜 V} (hQ : Q.Nondegenerate) :
    QuadraticMap.IsDefinite Q ↔ sigPos Q = 0 ∨ sigNeg Q = 0 := by
  let _ : Invertible (2 : 𝕜) := invertibleOfNonzero (by norm_num)
  exact isDefinite_iff_sigPos_eq_zero_or_sigNeg_eq_zero_of_radical_eq_bot hQ.radical_eq_bot

/-- A quadratic form `Q` on a finite-dimensional space over a linearly ordered field is definite
iff `|(sigPos Q : ℤ) - sigNeg Q| = Module.finrank 𝕜 V`. -/
theorem isDefinite_iff_natAbs_sigPos_sub_sigNeg_eq_finrank (Q : QuadraticForm 𝕜 V) :
    QuadraticMap.IsDefinite Q ↔ ((sigPos Q : ℤ) - sigNeg Q).natAbs = Module.finrank 𝕜 V := by
  have hsum : sigPos Q + sigNeg Q + Module.finrank 𝕜 Q.radical = Module.finrank 𝕜 V :=
    _root_.QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  constructor
  · intro hdef
    have hrad : Q.radical = ⊥ := hdef.anisotropic.radical_eq_bot
    have hfin : Module.finrank 𝕜 Q.radical = 0 := by rw [hrad, finrank_bot]
    have hor := (isDefinite_iff_sigPos_eq_zero_or_sigNeg_eq_zero_of_radical_eq_bot hrad).mp hdef
    omega
  · intro habs
    have hrad0 : Module.finrank 𝕜 Q.radical = 0 := by omega
    have hrad : Q.radical = ⊥ := Submodule.finrank_eq_zero.mp hrad0
    have hor : sigPos Q = 0 ∨ sigNeg Q = 0 := by omega
    exact (isDefinite_iff_sigPos_eq_zero_or_sigNeg_eq_zero_of_radical_eq_bot hrad).mpr hor

end OrderedField

end QuadraticForm

namespace LinearMap.BilinForm

section General

variable {R M : Type*} [CommRing R] [LinearOrder R] [AddCommGroup M] [Module R M]

/-- If the quadratic form of a bilinear form is definite, then the bilinear form is anisotropic. -/
theorem isAnisotropic_of_isDefinite {B : LinearMap.BilinForm R M}
    (hB : QuadraticMap.IsDefinite B.toQuadraticMap) :
    B.IsAnisotropic :=
  B.isAnisotropic_iff_toQuadraticMap.mpr hB.anisotropic

omit [LinearOrder R] in
/-- An anisotropic bilinear form admits no nonzero subspace `W ≤ B.orthogonal W`. -/
theorem eq_bot_of_isAnisotropic_of_le_orthogonal {B : LinearMap.BilinForm R M}
    (hB : B.IsAnisotropic) {W : Submodule R M} (hW : W ≤ B.orthogonal W) : W = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  exact hB x ((LinearMap.BilinForm.mem_orthogonal_iff.mp (hW hx)) x hx)

/-- A bilinear form with definite quadratic map admits no nonzero subspace `W ≤ B.orthogonal W`. -/
theorem eq_bot_of_isDefinite_of_le_orthogonal {B : LinearMap.BilinForm R M}
    (hB : QuadraticMap.IsDefinite B.toQuadraticMap) {W : Submodule R M}
    (hW : W ≤ B.orthogonal W) :
    W = ⊥ :=
  eq_bot_of_isAnisotropic_of_le_orthogonal (isAnisotropic_of_isDefinite hB) hW

end General

section OrderedField

variable {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]

/-- For any bilinear form `B` on a finite-dimensional space over a linearly ordered field,
`QuadraticMap.IsDefinite B.toQuadraticMap` holds iff
`|(sigPos B.toQuadraticMap : ℤ) - sigNeg B.toQuadraticMap| = Module.finrank 𝕜 V`. -/
theorem isDefinite_toQuadraticMap_iff_natAbs_sigPos_sub_sigNeg_eq_finrank
    (B : LinearMap.BilinForm 𝕜 V) :
    QuadraticMap.IsDefinite B.toQuadraticMap ↔
      ((_root_.sigPos B.toQuadraticMap : ℤ) - _root_.sigNeg B.toQuadraticMap).natAbs =
        Module.finrank 𝕜 V :=
  QuadraticForm.isDefinite_iff_natAbs_sigPos_sub_sigNeg_eq_finrank B.toQuadraticMap

/-- If `|(sigPos B.toQuadraticMap : ℤ) - sigNeg B.toQuadraticMap| = Module.finrank 𝕜 V`, then
no nonzero subspace `W ≤ V` is annihilated by `B`. -/
theorem eq_bot_of_le_orthogonal_of_natAbs_sigPos_sub_sigNeg_eq_finrank
    {B : LinearMap.BilinForm 𝕜 V}
    (hsig : ((_root_.sigPos B.toQuadraticMap : ℤ) - _root_.sigNeg B.toQuadraticMap).natAbs =
      Module.finrank 𝕜 V)
    {W : Submodule 𝕜 V} (hW : W ≤ B.orthogonal W) : W = ⊥ :=
  eq_bot_of_isDefinite_of_le_orthogonal
    ((isDefinite_toQuadraticMap_iff_natAbs_sigPos_sub_sigNeg_eq_finrank B).mpr hsig) hW

end OrderedField

section Witnesses

/-- Standard Euclidean inner product on `ℚ²`. -/
@[expose]
def dotProductFinTwoRat : LinearMap.BilinForm ℚ (Fin 2 → ℚ) :=
  Matrix.toBilin' (Matrix.of fun i j : Fin 2 ↦ if i = j then (1 : ℚ) else 0)

/-- Symmetric hyperbolic bilinear form on `ℚ²`. -/
@[expose]
def hyperbolicFinTwoRat : LinearMap.BilinForm ℚ (Fin 2 → ℚ) :=
  Matrix.toBilin' (Matrix.of fun i j : Fin 2 ↦ if i ≠ j then (1 : ℚ) else 0)

/-- Positive `[Nontrivial]` witness: the standard Euclidean form on `ℚ²` is definite and admits
no nonzero annihilated subspace. -/
theorem isDefinite_dotProduct_finTwo_rat :
    QuadraticMap.IsDefinite dotProductFinTwoRat.toQuadraticMap ∧
      ∀ W : Submodule ℚ (Fin 2 → ℚ), W ≤ dotProductFinTwoRat.orthogonal W → W = ⊥ := by
  have hpos : dotProductFinTwoRat.toQuadraticMap.PosDef := by
    intro x hx
    rw [BilinMap.toQuadraticMap_apply]
    change 0 < (Matrix.toBilin' (Matrix.of fun i j : Fin 2 ↦ if i = j then (1 : ℚ) else 0)) x x
    rw [Matrix.toBilin'_apply']
    suffices 0 < x 0 * x 0 + x 1 * x 1 by
      simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using this
    have hx0 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> tauto)
    rcases hx0 with h0 | h1
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h0) (mul_self_nonneg (x 1))
    · exact add_pos_of_nonneg_of_pos (mul_self_nonneg (x 0)) (mul_self_pos.mpr h1)
  have hdef : QuadraticMap.IsDefinite dotProductFinTwoRat.toQuadraticMap := hpos.isDefinite
  exact ⟨hdef, fun W hW ↦ eq_bot_of_isDefinite_of_le_orthogonal hdef hW⟩

/-- Negative-definite `[Nontrivial]` witness: the negated Euclidean form on `ℚ²` is definite. -/
theorem isDefinite_neg_dotProduct_finTwo_rat :
    QuadraticMap.IsDefinite (-dotProductFinTwoRat).toQuadraticMap := by
  rw [BilinMap.toQuadraticMap_neg, QuadraticMap.isDefinite_neg_iff]
  exact isDefinite_dotProduct_finTwo_rat.1

/-- Negative `[Nontrivial]` sharpness witness: the hyperbolic plane form on `ℚ²` is not
definite, and admits a nonzero annihilated subspace `span ℚ {![1, 0]}`. -/
theorem not_isDefinite_hyperbolicFinTwo_rat :
    ¬ QuadraticMap.IsDefinite hyperbolicFinTwoRat.toQuadraticMap ∧
      ∃ W : Submodule ℚ (Fin 2 → ℚ), W ≠ ⊥ ∧ W ≤ hyperbolicFinTwoRat.orthogonal W := by
  let v : Fin 2 → ℚ := ![1, 0]
  have hv0 : v ≠ 0 := fun h ↦ by
    have h0 : v 0 = (0 : Fin 2 → ℚ) 0 := congrFun h 0
    simp [v] at h0
  have hvv : hyperbolicFinTwoRat v v = 0 := by
    change (Matrix.toBilin' (Matrix.of fun i j : Fin 2 ↦ if i ≠ j then (1 : ℚ) else 0)) v v = 0
    rw [Matrix.toBilin'_apply']
    simp [v, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hWne : Submodule.span ℚ {v} ≠ ⊥ := Submodule.span_singleton_eq_bot.not.mpr hv0
  refine ⟨fun hdef ↦ hv0 (hdef.anisotropic v (by simpa using hvv)),
    Submodule.span ℚ {v}, hWne, ?_⟩
  intro x hx y hy
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
  change hyperbolicFinTwoRat (b • v) (a • v) = 0
  simp [map_smul, smul_eq_mul, hvv]

end Witnesses

end LinearMap.BilinForm
