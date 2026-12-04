/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Pseudodifferential.Subprincipal
public import TauCeti.Analysis.Pseudodifferential.Adjoint.Classical

/-!
# Classical Formal Adjoints and Subprincipal Conjugate-Symmetry

This module develops pointwise Hilbert-space adjunction on classical pseudodifferential symbols and
establishes the Duistermaat–Hörmander subprincipal conjugate-symmetry identity
`σ^sub(a*) = (σ^sub(a))†` on top of `TauCeti.ClassicalSymbol.adjoint` and
`TauCeti.ClassicalSymbol.adjointTerm`, proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.ClassicalSymbol.pointwiseAdjoint`: classical promotion of the naive pointwise
  Hilbert-space adjoint `a†(x, ξ) = (a(x, ξ))†`, requiring no compact spatial support.

## Main results

- `PaperLib.HomogeneousSymbol.adjoint_smul`,
  `PaperLib.HomogeneousSymbol.spatialDeriv_adjoint`,
  `PaperLib.HomogeneousSymbol.frequencyDeriv_adjoint`,
  `PaperLib.HomogeneousSymbol.poissonBracket_adjoint`: conjugate-linearity of pointwise
  Hilbert-space adjunction on homogeneous symbols, commutativity with spatial and frequency
  directional derivatives, and reversal of the operator-valued cotangent Poisson bracket.
- `PaperLib.HomogeneousSymbol.coefficient_adjointTerm_succ`: pointwise recursive evaluation of
  `TauCeti.HomogeneousSymbol.adjointTerm (k + 1) p`.
- `PaperLib.ClassicalSymbol.toSymbol_pointwiseAdjoint`,
  `PaperLib.ClassicalSymbol.term_pointwiseAdjoint`,
  `PaperLib.ClassicalSymbol.principal_pointwiseAdjoint`,
  `PaperLib.ClassicalSymbol.pointwiseAdjoint_pointwiseAdjoint`,
  `PaperLib.ClassicalSymbol.pointwiseAdjoint_zero`,
  `PaperLib.ClassicalSymbol.pointwiseAdjoint_add`,
  `PaperLib.ClassicalSymbol.pointwiseAdjoint_neg`,
  `PaperLib.ClassicalSymbol.pointwiseAdjoint_sub`,
  `PaperLib.ClassicalSymbol.pointwiseAdjoint_smul`,
  `PaperLib.ClassicalSymbol.subprincipal_pointwiseAdjoint`: algebraic laws and subprincipal
  formula for `pointwiseAdjoint`, exhibiting the sign-reversed half-divergence term.
- `PaperLib.ClassicalSymbol.adjointTerm_zero`,
  `PaperLib.ClassicalSymbol.adjointTerm_succ`: base and recursive step identities for
  `TauCeti.ClassicalSymbol.adjointTerm`.
- `PaperLib.ClassicalSymbol.eq_adjoint_of_toSymbol_eq`,
  `PaperLib.ClassicalSymbol.adjoint_add`,
  `PaperLib.ClassicalSymbol.adjoint_smul`,
  `PaperLib.ClassicalSymbol.adjoint_inclusion`: uniqueness, additivity, conjugate-linearity, and
  order-inclusion compatibility for `TauCeti.ClassicalSymbol.adjoint`.
- `PaperLib.ClassicalSymbol.subprincipal_adjoint`,
  `PaperLib.ClassicalSymbol.principal_adjoint_eq_self_of_isSmoothing_sub`,
  `PaperLib.ClassicalSymbol.subprincipal_adjoint_eq_self_of_isSmoothing_sub`: exact subprincipal
  conjugate-symmetry `σ^sub(a*) = (σ^sub(a))†` and formal self-adjointness corollaries modulo
  smoothing symbols.
- `PaperLib.ClassicalSymbol.exists_subprincipal_pointwiseAdjoint_ne_and_adjoint_ne_zero`:
  separation theorem on `CoordinateSpace 1` exhibiting a compactly spatially supported classical
  symbol of order `1` whose pointwise adjoint fails subprincipal conjugate-symmetry while its
  Kohn–Nirenberg formal adjoint satisfies `σ^sub(a*) = (σ^sub(a))† ≠ 0`.

## References

- J. J. Duistermaat and L. Hörmander, *Fourier integral operators. II*, Acta Math. **128** (1972),
  183–269, Section 5.2.
- L. Hörmander, *The Analysis of Linear Partial Differential Operators III: Pseudo-Differential
  Operators* (1985), Grundlehren der mathematischen Wissenschaften **274**, Springer-Verlag,
  Berlin, Section 18.1 (Definition 18.1.5, Theorem 18.1.7, and subprincipal symbols),
  ISBN 3-540-13828-5.
- [W. Rudin, *Functional analysis*][rudin1991] (1991), 2nd ed., McGraw-Hill, New York,
  Chapter 12 (Bounded linear operators on Hilbert spaces), ISBN 0-07-054236-8, Zbl 0867.46001.
- [L. Hörmander, *The analysis of linear partial differential operators. I: Distribution theory and
  Fourier analysis*][hormander2003] (2003), Classics in Mathematics, Springer, Berlin,
  Chapter VII (Section 7.1, Fourier transform and Schwartz space),
  ISBN 978-3-642-61497-2, doi:10.1007/978-3-642-61497-2.

## Tags

pseudodifferential operators, classical symbols, formal adjoint, subprincipal symbol
-/

public section

noncomputable section

open Filter Topology Finset MeasureTheory Real FourierTransform TauCeti
open scoped ContDiff RealInnerProductSpace

namespace PaperLib

namespace HomogeneousSymbol

open TauCeti.HomogeneousSymbol

/-! ### Pointwise Adjoint Compatibility with Derivatives and Poisson Brackets -/

section AdjointDeriv

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {m : ℝ}

private lemma fderiv_coefficient_adjoint (p : HomogeneousSymbol X E V W m) {z : X × E}
    (hz : z.2 ≠ 0) :
    fderiv ℝ p.adjoint.coefficient z =
      ContinuousLinearMap.adjointRealCLM.comp
        (fderiv ℝ p.coefficient z) := by
  have hf : p.adjoint.coefficient = ContinuousLinearMap.adjointRealCLM ∘ p.coefficient := by
    funext q
    simp
  rw [hf, fderiv_comp _ ContinuousLinearMap.adjointRealCLM.differentiableAt
    (p.differentiableAt_coefficient (p := z) hz),
    ContinuousLinearMap.fderiv]

/-- Pointwise Hilbert-space adjunction on homogeneous symbols is conjugate-linear over `ℂ`. -/
@[scoped simp]
theorem adjoint_smul (c : ℂ) (p : HomogeneousSymbol X E V W m) :
    (c • p).adjoint = star c • p.adjoint := by
  ext1
  funext z
  simp [LinearIsometryEquiv.map_smulₛₗ]

/-- Spatial directional derivatives commute with pointwise Hilbert-space adjunction on homogeneous
symbols. -/
@[scoped simp]
theorem spatialDeriv_adjoint (p : HomogeneousSymbol X E V W m) (v : X) :
    p.adjoint.spatialDeriv v = (p.spatialDeriv v).adjoint := by
  refine ext_of_ne_zero fun x ξ hξ ↦ ?_
  rw [coefficient_spatialDeriv_eq_fderiv _ _, coefficient_adjoint,
    coefficient_spatialDeriv_eq_fderiv _ _, fderiv_coefficient_adjoint p hξ]
  simp

/-- Frequency directional derivatives commute with pointwise Hilbert-space adjunction on
homogeneous symbols. -/
@[scoped simp]
theorem frequencyDeriv_adjoint (p : HomogeneousSymbol X E V W m) (w : E) :
    p.adjoint.frequencyDeriv w = (p.frequencyDeriv w).adjoint := by
  refine ext_of_ne_zero fun x ξ hξ ↦ ?_
  rw [coefficient_frequencyDeriv_eq_fderiv _ _ hξ, coefficient_adjoint,
    coefficient_frequencyDeriv_eq_fderiv _ _ hξ, fderiv_coefficient_adjoint p hξ]
  simp

end AdjointDeriv

section PoissonBracketAdjoint

variable {n : ℕ} {m m' : ℝ}
  {V W U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]

/-- The pointwise Hilbert-space adjoint of an operator-valued cotangent Poisson bracket reverses the
order of the factors with a minus sign: `{p, q}† = -{q†, p†}`. -/
theorem poissonBracket_adjoint
    (p : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) W U m')
    (q : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m) :
    (poissonBracket p q).adjoint =
      -(poissonBracket q.adjoint p.adjoint).castDegree (by ring) := by
  ext1
  funext z
  simp only [coefficient_adjoint, coefficient_poissonBracket, coefficient_neg,
    coefficient_castDegree, Pi.neg_apply, map_sum, map_sub, ContinuousLinearMap.adjoint_comp,
    spatialDeriv_adjoint, frequencyDeriv_adjoint, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [neg_sub]

end PoissonBracketAdjoint

section AdjointTermStep

variable {n : ℕ} {m : ℝ}
  {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- Pointwise evaluation of the recursive step
`TauCeti.HomogeneousSymbol.adjointTerm (k + 1) p`. -/
theorem coefficient_adjointTerm_succ (k : ℕ)
    (p : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m)
    (z : CoordinateSpace n × CoordinateSpace n) :
    (TauCeti.HomogeneousSymbol.adjointTerm (k + 1) p).coefficient z =
      (-Complex.I / (k + 1 : ℂ)) •
        ∑ j : Fin n,
          (TauCeti.HomogeneousSymbol.adjointTerm k
            ((p.frequencyDeriv (EuclideanSpace.single j 1)).spatialDeriv
              (EuclideanSpace.single j 1))).coefficient z := by
  simp [TauCeti.HomogeneousSymbol.adjointTerm_succ]

end AdjointTermStep

end HomogeneousSymbol

/-! ### Classical Pointwise Adjoint, Expansion Steps, and Subprincipal Conjugate-Symmetry -/

namespace ClassicalSymbol

open TauCeti.ClassicalSymbol

variable {n : ℕ} {m m' : ℝ}
  {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-! #### Pointwise Adjoint and Adjoint Expansion Step Laws -/

section PointwiseAndTerms

open ContinuousLinearMap (adjointRealCLM adjointRealCLM_apply)

/-- The pointwise Hilbert-space adjoint `a†(x, ξ) = (a(x, ξ))†` of a classical symbol `a` of order
`m`, lifted to a classical symbol of order `m` with homogeneous terms `(a_{m - j})†`. Unlike the
formal $L^2$-adjoint `TauCeti.ClassicalSymbol.adjoint`, this operation does not require compact
spatial support and reverses the sign of the half-divergence in `subprincipal_pointwiseAdjoint`. -/
def pointwiseAdjoint (a : ClassicalSymbol n V W m) : ClassicalSymbol n W V m where
  toSymbol := a.toSymbol.map adjointRealCLM
  term j := (a.term j).adjoint
  exists_remainder' := ⟨default, fun N ↦
    ⟨(a.remainder default N).map adjointRealCLM, fun p ↦ by
      simp only [Symbol.coefficient_map, adjointRealCLM_apply, coefficient_remainder,
        HomogeneousSymbol.coefficient_adjoint, map_sub, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Complex.coe_smul, LinearIsometryEquiv.map_smulₛₗ, Complex.conj_ofReal,
        Complex.coe_smul]⟩⟩

/-- The underlying full symbol of `pointwiseAdjoint a` is obtained by applying the pointwise
Hilbert-space adjoint `adjointRealCLM` to `a.toSymbol`. -/
@[simp, grind =]
theorem toSymbol_pointwiseAdjoint (a : ClassicalSymbol n V W m) :
    (pointwiseAdjoint a).toSymbol = a.toSymbol.map adjointRealCLM :=
  (rfl)

/-- The `j`-th homogeneous term of `pointwiseAdjoint a` is the pointwise adjoint `(a.term j)†`. -/
@[simp, grind =]
theorem term_pointwiseAdjoint (a : ClassicalSymbol n V W m) (j : ℕ) :
    (pointwiseAdjoint a).term j = (a.term j).adjoint :=
  (rfl)

/-- The principal symbol of `pointwiseAdjoint a` is the pointwise adjoint of `a.principal`. -/
@[simp]
theorem principal_pointwiseAdjoint (a : ClassicalSymbol n V W m) :
    (pointwiseAdjoint a).principal = a.principal.adjoint := by
  ext1
  funext z
  simp

/-- `PaperLib.ClassicalSymbol.pointwiseAdjoint` is an involution: `(a†)† = a`. -/
@[simp]
theorem pointwiseAdjoint_pointwiseAdjoint (a : ClassicalSymbol n V W m) :
    pointwiseAdjoint (pointwiseAdjoint a) = a := by
  ext : 2
  funext z
  simp

/-- The pointwise adjoint of the zero classical symbol vanishes. -/
@[simp]
theorem pointwiseAdjoint_zero : pointwiseAdjoint (0 : ClassicalSymbol n V W m) = 0 := by
  ext : 2
  funext z
  simp

/-- Additivity of `PaperLib.ClassicalSymbol.pointwiseAdjoint`. -/
@[simp]
theorem pointwiseAdjoint_add (a b : ClassicalSymbol n V W m) :
    pointwiseAdjoint (a + b) = pointwiseAdjoint a + pointwiseAdjoint b := by
  ext : 2
  funext z
  simp

/-- Negation compatibility of `PaperLib.ClassicalSymbol.pointwiseAdjoint`. -/
@[simp]
theorem pointwiseAdjoint_neg (a : ClassicalSymbol n V W m) :
    pointwiseAdjoint (-a) = -pointwiseAdjoint a := by
  ext : 2
  funext z
  simp

/-- Subtraction compatibility of `PaperLib.ClassicalSymbol.pointwiseAdjoint`. -/
@[simp]
theorem pointwiseAdjoint_sub (a b : ClassicalSymbol n V W m) :
    pointwiseAdjoint (a - b) = pointwiseAdjoint a - pointwiseAdjoint b := by
  ext : 2
  funext z
  simp

/-- Conjugate-linearity of `PaperLib.ClassicalSymbol.pointwiseAdjoint` with respect to complex
scalar multiplication. -/
@[simp]
theorem pointwiseAdjoint_smul (c : ℂ) (a : ClassicalSymbol n V W m) :
    pointwiseAdjoint (c • a) = star c • pointwiseAdjoint a := by
  ext : 2
  funext z
  simp [LinearIsometryEquiv.map_smulₛₗ]

/-- The subprincipal symbol of the naive pointwise adjoint `a†` equals
`(a_{m - 1})† + (i / 2) ∑ⱼ (∂_{xⱼ} ∂_{ξⱼ} a_m)† = (σ^sub(a))† + i ∑ⱼ (∂_{xⱼ} ∂_{ξⱼ} a_m)†`,
exhibiting the residual derivative discrepancy that the formal $L^2$-adjoint `a*` cancels. -/
theorem subprincipal_pointwiseAdjoint (a : ClassicalSymbol n V W m) :
    (pointwiseAdjoint a).subprincipal =
      ((a.term 1).adjoint).castDegree (by simp) +
        (Complex.I / 2 : ℂ) •
          ∑ j : Fin n,
            ((a.principal.frequencyDeriv (EuclideanSpace.single j 1)).spatialDeriv
              (EuclideanSpace.single j 1)).adjoint := by
  rw [subprincipal_def]
  simp [PaperLib.HomogeneousSymbol.spatialDeriv_adjoint,
    PaperLib.HomogeneousSymbol.frequencyDeriv_adjoint]

/-- Base case (`k = 0`) of `TauCeti.ClassicalSymbol.adjointTerm`: `a.adjointTerm 0` is
`pointwiseAdjoint a` transported to order `m - 0`. -/
theorem adjointTerm_zero (a : ClassicalSymbol n V W m) :
    a.adjointTerm 0 = inclusion 0 (by simp) (pointwiseAdjoint a) := by
  ext1
  ext1
  funext p
  simp [Symbol.adjointTerm_zero]

/-- Recursive step (`k + 1`) of `TauCeti.ClassicalSymbol.adjointTerm`:
`a.adjointTerm (k + 1) = (-i / (k + 1)) ∑_j (spatialDeriv j (frequencyDeriv j a)).adjointTerm k`,
transported to order `m - (k + 1)`. -/
theorem adjointTerm_succ (a : ClassicalSymbol n V W m) (k : ℕ) :
    a.adjointTerm (k + 1) =
      inclusion 0 (by push_cast; ring)
        ((-Complex.I / (k + 1 : ℂ)) •
          ∑ j : Fin n, (spatialDeriv j (frequencyDeriv j a)).adjointTerm k) := by
  ext1
  ext1
  funext p
  simp [Symbol.adjointTerm_succ]

end PointwiseAndTerms

/-! #### Algebraic Laws and Subprincipal Conjugate-Symmetry for the Formal $L^2$-Adjoint -/

section FormalAdjoint

/-- Uniqueness of the classical lift of `a*`: any classical symbol of order `m` whose full symbol
equals `a.toSymbol.adjoint ha` coincides with `a.adjoint ha`. -/
theorem eq_adjoint_of_toSymbol_eq {a : ClassicalSymbol n V W m}
    (ha : a.toSymbol.HasCompactSpatialSupport) {b : ClassicalSymbol n W V m}
    (hb : b.toSymbol = a.toSymbol.adjoint ha) :
    b = a.adjoint ha :=
  ClassicalSymbol.ext (hb.trans (toSymbol_adjoint a ha).symm)

/-- Additivity of the classical formal adjoint. -/
theorem adjoint_add (a b : ClassicalSymbol n V W m)
    (ha : a.toSymbol.HasCompactSpatialSupport) (hb : b.toSymbol.HasCompactSpatialSupport)
    (hab : (a + b).toSymbol.HasCompactSpatialSupport := by
      rw [TauCeti.ClassicalSymbol.toSymbol_add]; exact .add (by assumption) (by assumption)) :
    (a + b).adjoint hab = a.adjoint ha + b.adjoint hb := by
  ext1
  ext1
  funext ⟨y, ξ⟩
  rw [toSymbol_adjoint, Symbol.coefficient_adjoint, toSymbol_add (a := a.adjoint ha),
    Symbol.coefficient_add, Pi.add_apply, toSymbol_adjoint, toSymbol_adjoint,
    Symbol.coefficient_adjoint, Symbol.coefficient_adjoint, toSymbol_add]
  have hint_a := ha.integrable_fourierChar_smul_fourier_slice_sub_smul (2 * π) y ξ
  have hint_b := hb.integrable_fourierChar_smul_fourier_slice_sub_smul (2 * π) y ξ
  have hslice :
      (∫ θ, (𝐞 ⟪θ, y⟫ : ℂ) •
          𝓕 (fun x ↦ (a.toSymbol + b.toSymbol).coefficient (x, ξ - (2 * π) • θ)) θ) =
        (∫ θ, (𝐞 ⟪θ, y⟫ : ℂ) • 𝓕 (fun x ↦ a.toSymbol.coefficient (x, ξ - (2 * π) • θ)) θ) +
          (∫ θ, (𝐞 ⟪θ, y⟫ : ℂ) • 𝓕 (fun x ↦ b.toSymbol.coefficient (x, ξ - (2 * π) • θ)) θ) := by
    rw [← integral_add hint_a hint_b]
    refine integral_congr_ae (.of_forall fun θ ↦ ?_)
    dsimp only
    rw [ha.fourier_slice_add hb, smul_add]
  rw [hslice, map_add]

/-- Conjugate-linearity of the classical formal adjoint under scalar multiplication by `c ∈ ℂ`. -/
theorem adjoint_smul (c : ℂ) (a : ClassicalSymbol n V W m)
    (ha : a.toSymbol.HasCompactSpatialSupport)
    (hca : (c • a).toSymbol.HasCompactSpatialSupport := by
      rw [TauCeti.ClassicalSymbol.toSymbol_smul]; exact .smul (by assumption) _) :
    (c • a).adjoint hca = star c • a.adjoint ha := by
  ext1
  ext1
  funext ⟨y, ξ⟩
  rw [toSymbol_adjoint, Symbol.coefficient_adjoint, toSymbol_smul (a := a.adjoint ha),
    Symbol.coefficient_smul, Pi.smul_apply, toSymbol_adjoint, Symbol.coefficient_adjoint,
    toSymbol_smul]
  have hslice :
      (∫ θ, (𝐞 ⟪θ, y⟫ : ℂ) •
          𝓕 (fun x ↦ (c • a.toSymbol).coefficient (x, ξ - (2 * π) • θ)) θ) =
        c • ∫ θ, (𝐞 ⟪θ, y⟫ : ℂ) • 𝓕 (fun x ↦ a.toSymbol.coefficient (x, ξ - (2 * π) • θ)) θ := by
    rw [← integral_smul]
    refine integral_congr_ae (.of_forall fun θ ↦ ?_)
    dsimp only
    rw [ha.fourier_slice_smul c, smul_comm]
  rw [hslice, LinearIsometryEquiv.map_smulₛₗ]
  rfl

/-- Compatibility of the classical formal adjoint with order inclusion `inclusion k hk`. -/
theorem adjoint_inclusion (k : ℕ) (hk : m' = m - k) (b : ClassicalSymbol n V W m')
    (hb : b.toSymbol.HasCompactSpatialSupport)
    (hbi : (inclusion k hk b).toSymbol.HasCompactSpatialSupport := by
      rw [TauCeti.ClassicalSymbol.toSymbol_inclusion]; exact .inclusion (by assumption) _) :
    (inclusion k hk b).adjoint hbi = inclusion k hk (b.adjoint hb) := by
  ext1
  ext1
  funext ⟨y, ξ⟩
  simp [Symbol.coefficient_adjoint]

/-- **Subprincipal conjugate-symmetry.** For every compactly spatially supported classical symbol
`a` between complex Hilbert spaces, the subprincipal symbol of its formal $L^2$-adjoint is the
exact pointwise Hilbert-space adjoint of its subprincipal symbol:
`σ^sub(a*) = (σ^sub(a))†`, with zero residual derivative correction. -/
@[simp]
theorem subprincipal_adjoint (a : ClassicalSymbol n V W m)
    (ha : a.toSymbol.HasCompactSpatialSupport) :
    (a.adjoint ha).subprincipal = a.subprincipal.adjoint := by
  ext1
  funext z
  rw [coefficient_subprincipal, coefficient_term_one_adjoint, principal_adjoint,
    HomogeneousSymbol.coefficient_adjoint, coefficient_subprincipal]
  simp only [PaperLib.HomogeneousSymbol.frequencyDeriv_adjoint,
    PaperLib.HomogeneousSymbol.spatialDeriv_adjoint,
    HomogeneousSymbol.coefficient_adjoint, map_add, LinearIsometryEquiv.map_smulₛₗ, map_sum,
    principal_def, HomogeneousSymbol.frequencyDeriv_castDegree,
    HomogeneousSymbol.spatialDeriv_castDegree, HomogeneousSymbol.coefficient_castDegree]
  have hconj : (starRingEnd ℂ) (Complex.I / 2) = -(Complex.I / 2) := by
    rw [map_div₀, Complex.conj_I, map_ofNat, neg_div]
  rw [hconj]
  set S := ∑ j : Fin n,
    ContinuousLinearMap.adjoint
      (((a.term 0).frequencyDeriv (EuclideanSpace.single j 1)).spatialDeriv
        (EuclideanSpace.single j 1) |>.coefficient z)
  calc
    ContinuousLinearMap.adjoint ((a.term 1).coefficient z) - Complex.I • S +
        (Complex.I / 2 : ℂ) • S
      = ContinuousLinearMap.adjoint ((a.term 1).coefficient z) +
          ((-Complex.I + Complex.I / 2 : ℂ) • S) := by
        rw [sub_eq_add_neg, add_assoc, ← neg_smul, ← add_smul]
    _ = ContinuousLinearMap.adjoint ((a.term 1).coefficient z) +
        (-(Complex.I / 2) : ℂ) • S := by
        congr 2
        ring

/-- If an endomorphism-valued classical symbol `a` is formally self-adjoint modulo smoothing
symbols (`a* - a ∈ S^{-∞}`), then its principal symbol is pointwise self-adjoint. -/
theorem principal_adjoint_eq_self_of_isSmoothing_sub {a : ClassicalSymbol n V V m}
    (ha : a.toSymbol.HasCompactSpatialSupport)
    (hsa : (a.toSymbol.adjoint ha - a.toSymbol).IsSmoothing) :
    a.principal.adjoint = a.principal := by
  have hsa' : ((a.adjoint ha).toSymbol - a.toSymbol).IsSmoothing := by
    simpa [toSymbol_adjoint] using hsa
  have hterms : (a.adjoint ha).term = a.term :=
    (isSmoothing_toSymbol_sub_iff (a := a.adjoint ha) (b := a)).1 hsa'
  calc
    a.principal.adjoint = (a.adjoint ha).principal := (principal_adjoint a ha).symm
    _ = a.principal := by rw [principal_def, principal_def, hterms]

/-- If an endomorphism-valued classical symbol `a` is formally self-adjoint modulo smoothing
symbols (`a* - a ∈ S^{-∞}`), then its subprincipal symbol is pointwise self-adjoint. -/
theorem subprincipal_adjoint_eq_self_of_isSmoothing_sub {a : ClassicalSymbol n V V m}
    (ha : a.toSymbol.HasCompactSpatialSupport)
    (hsa : (a.toSymbol.adjoint ha - a.toSymbol).IsSmoothing) :
    a.subprincipal.adjoint = a.subprincipal := by
  have hsa' : ((a.adjoint ha).toSymbol - a.toSymbol).IsSmoothing := by
    simpa [toSymbol_adjoint] using hsa
  have hterms : (a.adjoint ha).term = a.term :=
    (isSmoothing_toSymbol_sub_iff (a := a.adjoint ha) (b := a)).1 hsa'
  have hprin : (a.adjoint ha).principal = a.principal := by
    rw [principal_adjoint, principal_adjoint_eq_self_of_isSmoothing_sub ha hsa]
  calc
    a.subprincipal.adjoint = (a.adjoint ha).subprincipal := (subprincipal_adjoint a ha).symm
    _ = a.subprincipal := by rw [subprincipal_def, subprincipal_def, hterms, hprin]

end FormalAdjoint

/-! ### Separation Between Pointwise and Formal Adjoints -/

section Separation

/-- Concrete separation theorem on `CoordinateSpace 1` (`V = W = ℂ`): there exists a compactly
spatially supported classical symbol `a` of order `1` whose naive pointwise adjoint `a†` fails
subprincipal conjugate-symmetry (`(pointwiseAdjoint a).subprincipal ≠ a.subprincipal.adjoint`),
while its Kohn–Nirenberg formal adjoint `a.adjoint ha` satisfies
`(a.adjoint ha).subprincipal = a.subprincipal.adjoint ≠ 0`. -/
theorem exists_subprincipal_pointwiseAdjoint_ne_and_adjoint_ne_zero :
    ∃ (a : ClassicalSymbol 1 ℂ ℂ 1) (ha : a.toSymbol.HasCompactSpatialSupport),
      (pointwiseAdjoint a).subprincipal ≠ a.subprincipal.adjoint ∧
        (a.adjoint ha).subprincipal = a.subprincipal.adjoint ∧
          (a.adjoint ha).subprincipal ≠ 0 := by
  -- Step 1: Build `a(x, ξ) = χ(ξ) ψ(x) ξ₀ id` with compact spatial support `tsupport ψ`.
  let e₀ : CoordinateSpace 1 := EuclideanSpace.single 0 1
  let φ : ContDiffBump (0 : CoordinateSpace 1) := ⟨1, 2, one_pos, one_lt_two⟩
  let proj₀ : CoordinateSpace 1 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
  let ψ : CoordinateSpace 1 → ℝ := fun x ↦ proj₀ x * φ x
  have hψ_smooth : ContDiff ℝ ∞ ψ := proj₀.contDiff.mul φ.contDiff
  have hψ_supp : HasCompactSupport ψ := φ.hasCompactSupport.mul_left
  let f : CoordinateSpace 1 × CoordinateSpace 1 → ℂ →L[ℂ] ℂ := fun q ↦
    (ψ q.1 * proj₀ q.2 : ℝ) • ContinuousLinearMap.id ℂ ℂ
  have hf_smooth : ContDiff ℝ ∞ f := by
    change ContDiff ℝ ∞ (fun q : CoordinateSpace 1 × CoordinateSpace 1 ↦
      ((1 : ℝ →L[ℝ] ℝ).smulRight (ContinuousLinearMap.id ℂ ℂ))
        ((ψ ∘ Prod.fst) q * (proj₀.comp
          (ContinuousLinearMap.snd ℝ (CoordinateSpace 1) (CoordinateSpace 1)) q)))
    exact ((1 : ℝ →L[ℝ] ℝ).smulRight (ContinuousLinearMap.id ℂ ℂ)).contDiff.comp
      ((hψ_smooth.comp contDiff_fst).mul
        (proj₀.comp (ContinuousLinearMap.snd ℝ (CoordinateSpace 1) (CoordinateSpace 1))).contDiff)
  let p : HomogeneousSymbol (CoordinateSpace 1) (CoordinateSpace 1) ℂ ℂ 1 :=
    HomogeneousSymbol.mk' f hf_smooth.contDiffOn fun x ξ _hξ t _ht ↦ by
      simp only [f, map_smul, smul_eq_mul, Real.rpow_one]
      ext1
      simp only [smul_apply, ContinuousLinearMap.id_apply, Complex.real_smul]
      push_cast
      ring
  let χ : FrequencyCutoff (CoordinateSpace 1) := default
  let a : ClassicalSymbol 1 ℂ ℂ 1 := ofHomogeneous χ p
  have ha : a.toSymbol.HasCompactSpatialSupport := by
    rw [Symbol.hasCompactSpatialSupport_iff]
    refine ⟨tsupport ψ, hψ_supp, fun x hx ξ ↦ ?_⟩
    have hψx : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp only [a, toSymbol_ofHomogeneous, HomogeneousSymbol.coefficient_cutoffSymbol]
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp
    · simp [p, HomogeneousSymbol.coefficient_mk'_of_ne_zero _ _ _ hξ, f, hψx]
  -- Step 2: Compute `((p.frequencyDeriv e₀).spatialDeriv e₀).coefficient (0, e₀) = id`.
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    have h1 : e₀ 0 = 0 := by simp [h]
    simp [e₀] at h1
  have hfreq : ∀ y : CoordinateSpace 1,
      (p.frequencyDeriv e₀).coefficient (y, e₀) = (ψ y : ℝ) • ContinuousLinearMap.id ℂ ℂ := by
    intro y
    rw [HomogeneousSymbol.coefficient_frequencyDeriv p e₀ he₀_ne]
    have hev : (fun η : CoordinateSpace 1 ↦ p.coefficient (y, η)) =ᶠ[𝓝 e₀]
        fun η ↦ f (y, η) := by
      filter_upwards [isOpen_ne.mem_nhds he₀_ne] with η hη
      exact HomogeneousSymbol.coefficient_mk'_of_ne_zero _ _ _ hη
    rw [hev.fderiv_eq]
    let Lη : CoordinateSpace 1 →L[ℝ] ℂ →L[ℂ] ℂ :=
      ((1 : ℝ →L[ℝ] ℝ).smulRight (ContinuousLinearMap.id ℂ ℂ)).comp (ψ y • proj₀)
    have hLη : (fun η : CoordinateSpace 1 ↦ f (y, η)) = Lη := by
      funext η
      simp [f, Lη, mul_smul]
    rw [hLη, Lη.fderiv]
    simp [Lη, proj₀, e₀]
  have hspat : ((p.frequencyDeriv (EuclideanSpace.single 0 1)).spatialDeriv
      (EuclideanSpace.single 0 1)).coefficient (0, e₀) = ContinuousLinearMap.id ℂ ℂ := by
    change ((p.frequencyDeriv e₀).spatialDeriv e₀).coefficient (0, e₀) =
      ContinuousLinearMap.id ℂ ℂ
    rw [HomogeneousSymbol.coefficient_spatialDeriv _ e₀]
    simp only [hfreq]
    let Ly : CoordinateSpace 1 →L[ℝ] ℂ →L[ℂ] ℂ :=
      ((1 : ℝ →L[ℝ] ℝ).smulRight (ContinuousLinearMap.id ℂ ℂ)).comp proj₀
    have hev_y : (fun y : CoordinateSpace 1 ↦ (ψ y : ℝ) • ContinuousLinearMap.id ℂ ℂ) =ᶠ[𝓝 0]
        Ly := by
      filter_upwards [Metric.ball_mem_nhds (0 : CoordinateSpace 1) one_pos] with y hy
      have hφy : φ y = 1 :=
        φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
      simp [ψ, hφy, Ly]
    rw [hev_y.fderiv_eq, Ly.fderiv]
    simp [Ly, proj₀, e₀]
  -- Step 3: Evaluate `a.subprincipal.adjoint` and `(pointwiseAdjoint a).subprincipal` at `(0, e₀)`.
  have hadj_val : a.subprincipal.adjoint.coefficient (0, e₀) 1 = -(Complex.I / 2) := by
    rw [HomogeneousSymbol.coefficient_adjoint]
    simp only [a, subprincipal_ofHomogeneous, Fin.sum_univ_one, HomogeneousSymbol.coefficient_smul,
      Pi.smul_apply, hspat, LinearIsometryEquiv.map_smulₛₗ, ContinuousLinearMap.adjoint_id,
      smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
    rw [map_div₀, Complex.conj_I, map_ofNat, neg_div]
  have hpw_val : (pointwiseAdjoint a).subprincipal.coefficient (0, e₀) 1 = Complex.I / 2 := by
    rw [subprincipal_pointwiseAdjoint]
    simp only [a, term_ofHomogeneous_succ, HomogeneousSymbol.adjoint_zero,
      HomogeneousSymbol.castDegree_zero, zero_add, principal_ofHomogeneous, Fin.sum_univ_one,
      HomogeneousSymbol.coefficient_smul, HomogeneousSymbol.coefficient_adjoint, Pi.smul_apply,
      hspat, ContinuousLinearMap.adjoint_id, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, mul_one]
  -- Step 4: Conclude separation between pointwise and formal adjoints and nonvanishing.
  refine ⟨a, ha, ?_, subprincipal_adjoint a ha, ?_⟩
  · intro heq
    have h := congrArg (fun s : HomogeneousSymbol (CoordinateSpace 1) (CoordinateSpace 1) ℂ ℂ
        (1 - 1) ↦ s.coefficient (0, e₀) 1) heq
    rw [hpw_val, hadj_val] at h
    have hI0 : Complex.I = 0 := by linear_combination h
    exact Complex.I_ne_zero hI0
  · rw [subprincipal_adjoint]
    intro hzero
    have h := congrArg (fun s : HomogeneousSymbol (CoordinateSpace 1) (CoordinateSpace 1) ℂ ℂ
        (1 - 1) ↦ s.coefficient (0, e₀) 1) hzero
    rw [hadj_val] at h
    simp [Complex.I_ne_zero] at h

end Separation

end ClassicalSymbol

end PaperLib
