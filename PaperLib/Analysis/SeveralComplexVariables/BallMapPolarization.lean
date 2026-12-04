/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SeveralComplexVariables.KobayashiMetric
public import PaperLib.Analysis.SeveralComplexVariables.ProperBallMap.Basic
public import Mathlib.Topology.Maps.Proper.Basic

import PaperLib.Analysis.SeveralComplexVariables.DenominatorClearing
import PaperLib.Analysis.SeveralComplexVariables.UnitBallAutomorphism
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalization, Reduced Quotients, and Sphere Polarization of Rational Proper Ball Maps

This module develops the normalization and algebraic boundary polarization theory for rational
proper holomorphic mappings `f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin N)` between
complex Euclidean unit balls without poles on `Metric.ball 0 1`:

1. **Linear isometric slices**: pulling a ball map back along a linear isometric embedding
   `ι : E →ₗᵢ[𝕜] F` between normed spaces preserves unit-ball mapping and (when `E` is complete)
   properness; for `ℂ`-linear maps between complex Euclidean spaces it also preserves pole-free
   rationality.
2. **Origin normalization**: post-composing `f` with Rudin's involutive unit-ball automorphism
   `Complex.ballAutomorphism b` (`b ∈ Metric.ball 0 1`) preserves properness, pole-free
   rationality, and `unitaryInvariantSubgroup`, yielding an origin-normalized rational proper
   holomorphic ball map `g` with `g 0 = 0`.
3. **Reduced coprime polynomial representation**: clearing common irreducible factors in the UFD
   `MvPolynomial (Fin n) ℂ` and normalizing `Q(0) = 1` yields `G₀`-invariant polynomials `(P, Q)`
   satisfying `∑ j, ‖P j (ζ)‖ ^ 2 = ‖Q(ζ)‖ ^ 2` on `Metric.sphere 0 1`.
4. **Complexified sphere polarization in arbitrary dimension**: for any `n : ℕ`, the polarized
   defect polynomial `Q(z) Q̄(ξ) - ∑ j, P_j(z) P̄_j(ξ)` in `MvPolynomial (Fin n ⊕ Fin n) ℂ` is
   divisible by the polarized sphere kernel
   `1 - ∑ i : Fin n, MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i)`.

## Main definitions

* `PaperLib.SeveralComplexVariables.unitaryMvPolySubst`: linear coordinate substitution on
  `MvPolynomial (Fin n) ℂ` induced by `U : Matrix.unitaryGroup (Fin n) ℂ`.
* `PaperLib.SeveralComplexVariables.conjMvPolynomial`: coefficientwise complex conjugation on
  `MvPolynomial σ ℂ`.
* `PaperLib.SeveralComplexVariables.ballDefectPoly`: polarized defect polynomial
  `Q(z) Q̄(ξ) - ∑ j, P_j(z) P̄_j(ξ)` in `MvPolynomial (Fin n ⊕ Fin n) ℂ`.

## Main results

* `PaperLib.SeveralComplexVariables.mapsTo_ball_comp_linearIsometry`,
  `PaperLib.SeveralComplexVariables.isProperMap_ball_comp_linearIsometry`,
  `PaperLib.SeveralComplexVariables.isRationalBallMapOn_comp_linearMap`: linear isometric slice
  pullback lemmas.
* `PaperLib.SeveralComplexVariables.isProperMap_ballAutomorphism_restrict`,
  `PaperLib.SeveralComplexVariables.isRationalBallMapOn_comp_ballAutomorphism`,
  `PaperLib.SeveralComplexVariables.unitaryInvariantSubgroup_comp_ballAutomorphism`,
  `PaperLib.SeveralComplexVariables.exists_origin_normalized_rationalProperBallMap`: explicit
  `Complex.ballAutomorphism` composition lemmas and origin normalization.
* `PaperLib.SeveralComplexVariables.eval_aeval_unitaryMvPolySubst`,
  `PaperLib.SeveralComplexVariables.aeval_unitaryMvPolySubst_comp`,
  `PaperLib.SeveralComplexVariables.aeval_unitaryMvPolySubst_one`,
  `PaperLib.SeveralComplexVariables.exists_reduced_mvPolynomial_of_isRationalProperBallMap`:
  unitary substitution API, coprime UFD representation, `G₀`-invariance of `Q` and `P_j`, and
  unit-sphere norm identity.
* `PaperLib.SeveralComplexVariables.sphereKernel_dvd_ballDefectPoly`: divisibility of
  `ballDefectPoly P Q` by `1 - ∑ i : Fin n, MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i)`
  in `MvPolynomial (Fin n ⊕ Fin n) ℂ` for every `n : ℕ`.

## References

* J. A. Cima and T. J. Suffridge, *Boundary behavior of rational proper maps*, Duke Math. J. **60**
  (1990), no. 1, 135–138.
* D. Lichtblau, *Invariant proper holomorphic maps between balls*, Indiana Univ. Math. J. **41**
  (1992), no. 1, 213–231.
* J. P. D'Angelo, *Several Complex Variables and the Geometry of Real Hypersurfaces*, CRC Press,
  Boca Raton, FL, 1992.
-/

public section

open Filter Function Metric Set Topology
open scoped ComplexConjugate InnerProductSpace Matrix Polynomial

namespace PaperLib.SeveralComplexVariables

open PaperLib.ProperBallMap

/-! ### 1. Linear isometric slices and origin normalization -/

section SlicesAndNormalization

/-- Pulling a ball map `f` back along a linear isometric embedding preserves `MapsTo`
between open unit balls. -/
theorem mapsTo_ball_comp_linearIsometry {𝕜 E F G : Type*}
    [Semiring 𝕜] [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [SeminormedAddCommGroup G]
    [Module 𝕜 E] [Module 𝕜 F]
    {f : F → G}
    (hf : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1))
    (ι : E →ₗᵢ[𝕜] F) :
    Set.MapsTo (f ∘ ι) (Metric.ball 0 1) (Metric.ball 0 1) :=
  fun w hw ↦ hf (by simpa [mem_ball_zero_iff] using hw)

/-- Pulling a proper ball map `f` back along a linear isometric embedding from a complete normed
space yields a proper map between open unit balls. -/
theorem isProperMap_ball_comp_linearIsometry {𝕜 E F G : Type*}
    [Semiring 𝕜] [NormedAddCommGroup E] [NormedAddCommGroup F] [SeminormedAddCommGroup G]
    [Module 𝕜 E] [Module 𝕜 F] [CompleteSpace E]
    {f : F → G}
    (hf : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1))
    (hf_prop : IsProperMap (hf.restrict f (Metric.ball 0 1) (Metric.ball 0 1)))
    (ι : E →ₗᵢ[𝕜] F) :
    IsProperMap
      ((mapsTo_ball_comp_linearIsometry hf ι).restrict (f ∘ ι)
        (Metric.ball 0 1) (Metric.ball 0 1)) := by
  have hι_maps : Set.MapsTo ι (Metric.ball 0 1) (Metric.ball 0 1) :=
    fun w hw ↦ by simpa [mem_ball_zero_iff] using hw
  let ι_ball := hι_maps.restrict ι (Metric.ball 0 1) (Metric.ball 0 1)
  have hι_isom : Isometry ι_ball := fun x y ↦ ι.isometry x.1 y.1
  have hrange : Set.range ι_ball = Subtype.val ⁻¹' Set.range ι := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, rfl⟩
    · rintro ⟨x, hx⟩
      have hx_ball : x ∈ Metric.ball (0 : E) 1 := by
        have hy : ‖y.1‖ < 1 := mem_ball_zero_iff.mp y.2
        rw [← hx, ι.norm_map] at hy
        exact mem_ball_zero_iff.mpr hy
      exact ⟨⟨x, hx_ball⟩, Subtype.ext hx⟩
  have hclosed_range : IsClosed (Set.range ι_ball) := by
    rw [hrange]
    exact ι.isometry.isClosedEmbedding.isClosed_range.preimage continuous_subtype_val
  have hclosed_emb : Topology.IsClosedEmbedding ι_ball := ⟨hι_isom.isEmbedding, hclosed_range⟩
  exact hf_prop.comp hclosed_emb.isProperMap

private lemma eval_aeval_eq {σ τ : Type*} (g : σ → MvPolynomial τ ℂ) (x : τ → ℂ)
    (p : MvPolynomial σ ℂ) :
    MvPolynomial.eval x (MvPolynomial.aeval g p) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval x (g i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hp]

private lemma euclideanSpace_sum_apply {k : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → EuclideanSpace ℂ (Fin k)) (i : Fin k) :
    (∑ m ∈ s, g m) i = ∑ m ∈ s, g m i := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, PiLp.add_apply, ih]

private lemma euclideanSpace_eq_sum_single {k : ℕ} (w : EuclideanSpace ℂ (Fin k)) :
    w = ∑ m : Fin k, w m • EuclideanSpace.single m (1 : ℂ) := by
  ext i
  rw [euclideanSpace_sum_apply]
  simp

/-- Composing a pole-free rational map on `Metric.ball 0 1` with a `ℂ`-linear map preserving
`Metric.ball 0 1` yields a pole-free rational map on `Metric.ball 0 1`. -/
theorem isRationalBallMapOn_comp_linearMap {k n N : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin N)}
    (hf_rat : IsRationalBallMapOn f (Metric.ball 0 1))
    (L : EuclideanSpace ℂ (Fin k) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))
    (hL : Set.MapsTo L (Metric.ball 0 1) (Metric.ball 0 1)) :
    IsRationalBallMapOn (f ∘ L) (Metric.ball 0 1) := by
  rcases hf_rat with ⟨P, Q, hQ, hPQ⟩
  let subL : Fin n → MvPolynomial (Fin k) ℂ :=
    fun i ↦ ∑ m : Fin k, MvPolynomial.C (L (EuclideanSpace.single m 1) i) * MvPolynomial.X m
  have heval_subL (w : EuclideanSpace ℂ (Fin k)) (i : Fin n) :
      MvPolynomial.eval (fun m ↦ w m) (subL i) = L w i := by
    have hw : L w = ∑ m : Fin k, w m • L (EuclideanSpace.single m 1) := by
      conv_lhs => rw [euclideanSpace_eq_sum_single w, map_sum]
      exact Finset.sum_congr rfl fun m _ ↦ map_smul L (w m) _
    rw [hw, euclideanSpace_sum_apply]
    simp [subL, mul_comm]
  refine ⟨fun j ↦ MvPolynomial.aeval subL (P j), MvPolynomial.aeval subL Q,
    fun w hw ↦ ?_, fun w hw j ↦ ?_⟩
  · rw [eval_aeval_eq]
    have hfun : (fun i ↦ MvPolynomial.eval (fun m ↦ w m) (subL i)) = fun i ↦ L w i :=
      funext (heval_subL w)
    rw [hfun]
    exact hQ (L w) (hL hw)
  · simp only [Function.comp_apply]
    rw [eval_aeval_eq, eval_aeval_eq]
    have hfun : (fun i ↦ MvPolynomial.eval (fun m ↦ w m) (subL i)) = fun i ↦ L w i :=
      funext (heval_subL w)
    rw [hfun]
    exact hPQ (L w) (hL hw) j

/-- The restriction of Rudin's involutive unit-ball automorphism `Complex.ballAutomorphism b`
(`b ∈ Metric.ball 0 1`) to the open unit ball is a proper map. -/
theorem isProperMap_ballAutomorphism_restrict {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {b : E} (hb : b ∈ Metric.ball (0 : E) 1) :
    IsProperMap ((Complex.mapsTo_ballAutomorphism hb).restrict (Complex.ballAutomorphism b)
      (Metric.ball 0 1) (Metric.ball 0 1)) := by
  have hb_norm : ‖b‖ < 1 := mem_ball_zero_iff.mp hb
  have hmaps := Complex.mapsTo_ballAutomorphism hb
  have hcont := (Complex.differentiableOn_ballAutomorphism hb).continuousOn.mapsToRestrict hmaps
  let e : ↥(Metric.ball (0 : E) 1) ≃ₜ ↥(Metric.ball (0 : E) 1) :=
    { toFun := hmaps.restrict (Complex.ballAutomorphism b) (Metric.ball 0 1) (Metric.ball 0 1)
      invFun := hmaps.restrict (Complex.ballAutomorphism b) (Metric.ball 0 1) (Metric.ball 0 1)
      left_inv := fun w ↦ Subtype.ext
        (Complex.ballAutomorphism_invol hb_norm (mem_ball_zero_iff.mp w.2).le)
      right_inv := fun w ↦ Subtype.ext
        (Complex.ballAutomorphism_invol hb_norm (mem_ball_zero_iff.mp w.2).le)
      continuous_toFun := hcont
      continuous_invFun := hcont }
  exact e.isProperMap

/-- Post-composing a pole-free rational ball map `f` on `Metric.ball 0 1` with Rudin's unit-ball
automorphism `Complex.ballAutomorphism b` (`b ∈ Metric.ball 0 1`) yields a pole-free rational map
on `Metric.ball 0 1`. -/
theorem isRationalBallMapOn_comp_ballAutomorphism {n N : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin N)}
    {b : EuclideanSpace ℂ (Fin N)} (hb : b ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin N)) 1)
    (hf : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1))
    (hf_rat : IsRationalBallMapOn f (Metric.ball 0 1)) :
    IsRationalBallMapOn (Complex.ballAutomorphism b ∘ f) (Metric.ball 0 1) := by
  rcases hf_rat with ⟨P, Q, hQ, hPQ⟩
  have hb_norm : ‖b‖ < 1 := mem_ball_zero_iff.mp hb
  let s : ℝ := Real.sqrt (1 - ‖b‖ ^ 2)
  let A : EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N) :=
    (Complex.ballProjCLM b).toLinearMap +
      (s : ℂ) • (LinearMap.id - (Complex.ballProjCLM b).toLinearMap)
  let Q' : MvPolynomial (Fin n) ℂ :=
    Q - ∑ k : Fin N, MvPolynomial.C (star (b k)) * P k
  let P' : Fin N → MvPolynomial (Fin n) ℂ :=
    fun j ↦ MvPolynomial.C (b j) * Q -
      ∑ k : Fin N, MvPolynomial.C (A (EuclideanSpace.single k 1) j) * P k
  have hden_ne (z : EuclideanSpace ℂ (Fin n)) (hz : z ∈ Metric.ball 0 1) :
      1 - ⟪b, f z⟫_ℂ ≠ 0 := by
    intro h1
    have heq1 : ⟪b, f z⟫_ℂ = 1 := (sub_eq_zero.mp h1).symm
    have hle : ‖⟪b, f z⟫_ℂ‖ ≤ ‖b‖ * ‖f z‖ := norm_inner_le_norm b (f z)
    have hfz_lt : ‖f z‖ < 1 := mem_ball_zero_iff.mp (hf hz)
    rw [heq1, norm_one] at hle
    nlinarith [norm_nonneg b, norm_nonneg (f z)]
  have hQ'_eval (z : EuclideanSpace ℂ (Fin n)) (hz : z ∈ Metric.ball 0 1) :
      MvPolynomial.eval (fun i ↦ z i) Q' =
        MvPolynomial.eval (fun i ↦ z i) Q * (1 - ⟪b, f z⟫_ℂ) := by
    have hinner : ⟪b, f z⟫_ℂ =
        ∑ k : Fin N, star (b k) *
          (MvPolynomial.eval (fun i ↦ z i) (P k) / MvPolynomial.eval (fun i ↦ z i) Q) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [RCLike.inner_apply, hPQ z hz k, mul_comm]
      rfl
    have hQz : MvPolynomial.eval (fun i ↦ z i) Q ≠ 0 := hQ z hz
    dsimp only [Q']
    rw [map_sub, map_sum, hinner, mul_sub, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, MvPolynomial.eval_C]
    field_simp [hQz]
  refine ⟨P', Q', fun z hz ↦ ?_, fun z hz j ↦ ?_⟩
  · rw [hQ'_eval z hz]
    exact mul_ne_zero (hQ z hz) (hden_ne z hz)
  · have hQz : MvPolynomial.eval (fun i ↦ z i) Q ≠ 0 := hQ z hz
    have hdn : 1 - ⟪b, f z⟫_ℂ ≠ 0 := hden_ne z hz
    have hAfz : A (f z) j = ∑ k : Fin N, f z k * A (EuclideanSpace.single k 1) j := by
      have hsum : A (f z) = ∑ k : Fin N, f z k • A (EuclideanSpace.single k 1) := by
        conv_lhs => rw [euclideanSpace_eq_sum_single (f z), map_sum]
        exact Finset.sum_congr rfl fun k _ ↦ map_smul A (f z k) _
      rw [hsum, euclideanSpace_sum_apply]
      rfl
    have hP'_eval : MvPolynomial.eval (fun i ↦ z i) (P' j) =
        MvPolynomial.eval (fun i ↦ z i) Q * (b j - A (f z) j) := by
      dsimp only [P']
      rw [map_sub, map_mul, MvPolynomial.eval_C, mul_comm (b j), map_sum, hAfz, mul_sub,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, MvPolynomial.eval_C, hPQ z hz k]
      field_simp [hQz]
    have hφ_eq : Complex.ballAutomorphism b (f z) j =
        (1 - ⟪b, f z⟫_ℂ)⁻¹ * (b j - A (f z) j) := by
      have hvec : Complex.ballAutomorphism b (f z) = (1 - ⟪b, f z⟫_ℂ)⁻¹ • (b - A (f z)) := by
        rw [Complex.ballAutomorphism_def]
        dsimp only [A, s]
        simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
          LinearMap.id_apply, ContinuousLinearMap.coe_coe]
        abel_nf
      rw [hvec, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    simp only [Function.comp_apply]
    rw [hφ_eq, hP'_eval, hQ'_eval z hz]
    field_simp [hQz, hdn]

/-- Post-composing a ball map `f` with Rudin's involutive unit-ball automorphism
`Complex.ballAutomorphism b` (`b ∈ Metric.ball 0 1`) preserves `unitaryInvariantSubgroup`. -/
theorem unitaryInvariantSubgroup_comp_ballAutomorphism {n N : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin N)}
    {b : EuclideanSpace ℂ (Fin N)} (hb : b ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin N)) 1)
    (hf : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1)) :
    unitaryInvariantSubgroup (Complex.ballAutomorphism b ∘ f) = unitaryInvariantSubgroup f := by
  have hb_norm : ‖b‖ < 1 := mem_ball_zero_iff.mp hb
  ext U
  simp only [mem_unitaryInvariantSubgroup_iff, Function.comp_apply]
  refine forall₂_congr fun z hz ↦ ⟨fun hEq ↦ ?_, fun hEq ↦ congrArg _ hEq⟩
  have hUz : f (unitaryLinearIsometryEquiv U z) ∈ Metric.ball 0 1 :=
    hf (mapsTo_unitaryLinearIsometryEquiv_ball U hz)
  have hfz : f z ∈ Metric.ball 0 1 := hf hz
  have h1 := congrArg (Complex.ballAutomorphism b) hEq
  rwa [Complex.ballAutomorphism_invol hb_norm (mem_ball_zero_iff.mp hUz).le,
    Complex.ballAutomorphism_invol hb_norm (mem_ball_zero_iff.mp hfz).le] at h1

/-- **Origin normalization via target ball automorphisms**: post-composing a rational proper
ball map `f` with `Complex.ballAutomorphism (f 0)` produces a rational proper holomorphic ball
map `g` satisfying `g 0 = 0` and preserving `unitaryInvariantSubgroup`. -/
theorem exists_origin_normalized_rationalProperBallMap {n N : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin N)}
    (hf : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1))
    (hf_prop : IsProperMap (hf.restrict f (Metric.ball 0 1) (Metric.ball 0 1)))
    (hf_rat : IsRationalBallMapOn f (Metric.ball 0 1)) :
    ∃ (g : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin N))
      (hg : Set.MapsTo g (Metric.ball 0 1) (Metric.ball 0 1)),
      g 0 = 0 ∧
      DifferentiableOn ℂ g (Metric.ball 0 1) ∧
      IsProperMap (hg.restrict g (Metric.ball 0 1) (Metric.ball 0 1)) ∧
      IsRationalBallMapOn g (Metric.ball 0 1) ∧
      unitaryInvariantSubgroup g = unitaryInvariantSubgroup f := by
  have h0_ball : (0 : EuclideanSpace ℂ (Fin n)) ∈ Metric.ball 0 1 := mem_ball_self zero_lt_one
  have hb : f 0 ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin N)) 1 := hf h0_ball
  have hφ_maps : Set.MapsTo (Complex.ballAutomorphism (f 0)) (Metric.ball 0 1) (Metric.ball 0 1) :=
    Complex.mapsTo_ballAutomorphism hb
  have hg : Set.MapsTo (Complex.ballAutomorphism (f 0) ∘ f) (Metric.ball 0 1) (Metric.ball 0 1) :=
    hφ_maps.comp hf
  have hg_prop :
      IsProperMap (hg.restrict (Complex.ballAutomorphism (f 0) ∘ f)
        (Metric.ball 0 1) (Metric.ball 0 1)) := by
    have hcomp_eq :
        hg.restrict (Complex.ballAutomorphism (f 0) ∘ f) (Metric.ball 0 1) (Metric.ball 0 1) =
          (hφ_maps.restrict (Complex.ballAutomorphism (f 0)) (Metric.ball 0 1) (Metric.ball 0 1)) ∘
            (hf.restrict f (Metric.ball 0 1) (Metric.ball 0 1)) := by
      ext x
      rfl
    rw [hcomp_eq]
    exact (isProperMap_ballAutomorphism_restrict hb).comp hf_prop
  exact ⟨Complex.ballAutomorphism (f 0) ∘ f, hg, Complex.ballAutomorphism_self (f 0),
    (Complex.differentiableOn_ballAutomorphism hb).comp hf_rat.differentiableOn hf,
    hg_prop, isRationalBallMapOn_comp_ballAutomorphism hb hf hf_rat,
    unitaryInvariantSubgroup_comp_ballAutomorphism hb hf⟩

end SlicesAndNormalization

/-! ### 2. Reduced coprime representation and unitary invariance -/

section ReducedRepresentation

/-- The linear polynomial substitution `i ↦ ∑ k, U_{i, k} X_k` on `MvPolynomial (Fin n) ℂ`
induced by `U : Matrix.unitaryGroup (Fin n) ℂ`. -/
noncomputable def unitaryMvPolySubst {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    Fin n → MvPolynomial (Fin n) ℂ :=
  fun i ↦ ∑ k : Fin n, MvPolynomial.C (U.1 i k) * MvPolynomial.X k

/-- Coordinate evaluation of `unitaryMvPolySubst U` at index `i`. -/
@[simp]
theorem unitaryMvPolySubst_apply {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (i : Fin n) :
    unitaryMvPolySubst U i = ∑ k : Fin n, MvPolynomial.C (U.1 i k) * MvPolynomial.X k := by
  rfl

/-- Evaluating `MvPolynomial.aeval (unitaryMvPolySubst U) p` at `z` equals evaluating `p` at
`unitaryLinearIsometryEquiv U z`. -/
theorem eval_aeval_unitaryMvPolySubst {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (z : EuclideanSpace ℂ (Fin n)) (p : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.eval (fun i ↦ z i) (MvPolynomial.aeval (unitaryMvPolySubst U) p) =
      MvPolynomial.eval (fun i ↦ unitaryLinearIsometryEquiv U z i) p := by
  rw [eval_aeval_eq]
  have hfun : (fun i ↦ MvPolynomial.eval (fun k ↦ z k) (unitaryMvPolySubst U i)) =
      fun i ↦ unitaryLinearIsometryEquiv U z i := by
    ext i
    simp [unitaryMvPolySubst, unitaryLinearIsometryEquiv_apply, Matrix.mulVec, dotProduct]
  rw [hfun]

/-- Composition law for `unitaryMvPolySubst`: substituting by `U` then by `V` equals substituting
by `U * V`. -/
theorem aeval_unitaryMvPolySubst_comp {n : ℕ} (U V : Matrix.unitaryGroup (Fin n) ℂ)
    (p : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.aeval (unitaryMvPolySubst V) (MvPolynomial.aeval (unitaryMvPolySubst U) p) =
      MvPolynomial.aeval (unitaryMvPolySubst (U * V)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, hp]
    congr 1
    simp only [unitaryMvPolySubst, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hmul : (U * V).1 i m = ∑ k : Fin n, U.1 i k * V.1 k m := Matrix.mul_apply
    rw [hmul, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mul_assoc]

/-- The identity unitary matrix induces the identity substitution on `MvPolynomial (Fin n) ℂ`. -/
theorem aeval_unitaryMvPolySubst_one {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.aeval (unitaryMvPolySubst (1 : Matrix.unitaryGroup (Fin n) ℂ)) p = p := by
  have hsub : unitaryMvPolySubst (1 : Matrix.unitaryGroup (Fin n) ℂ) = MvPolynomial.X := by
    ext1 i
    simp [unitaryMvPolySubst, Matrix.one_apply]
  rw [hsub]
  exact DFunLike.congr_fun MvPolynomial.aeval_X_left p

private lemma mvPolynomial_eq_C_of_forall_eval_ne_zero :
    ∀ {n : ℕ} {u : MvPolynomial (Fin n) ℂ},
      (∀ x : Fin n → ℂ, MvPolynomial.eval x u ≠ 0) → u = MvPolynomial.C (MvPolynomial.eval 0 u)
  | 0, u, _ => by
    rw [MvPolynomial.eq_C_of_isEmpty u]
    simp
  | n + 1, u, hne => by
    let p := MvPolynomial.finSuccEquiv ℂ n u
    have hdeg : p.natDegree = 0 := by
      by_contra hpos
      have hp_ne : p ≠ 0 := fun h0 ↦ by simp [h0] at hpos
      have hlead_ne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp_ne
      have hex_y : ∃ y : Fin n → ℂ, MvPolynomial.eval y p.leadingCoeff ≠ 0 := by
        by_contra hall
        push Not at hall
        have hunc : ∀ _ : Fin n, ¬ (Set.univ : Set ℂ).Countable := fun _ hcnt ↦
          Set.not_countable_univ (α := ℝ)
            (Set.MapsTo.countable_of_injOn (fun _ _ ↦ trivial)
              Complex.ofReal_injective.injOn hcnt)
        exact hlead_ne (MvPolynomial.eq_zero_of_uncountable_pi_eval_eq_zero hunc
          fun y _ ↦ hall y)
      obtain ⟨y, hy⟩ := hex_y
      let py : ℂ[X] := p.map (MvPolynomial.eval y)
      have hpy_deg : py.natDegree = p.natDegree :=
        Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hy
      have hpy_pos : 0 < py.natDegree := by omega
      obtain ⟨x₀, hx₀⟩ :=
        IsAlgClosed.exists_root py (Polynomial.natDegree_pos_iff_degree_pos.mp hpy_pos).ne'
      refine hne (Fin.cons x₀ y) ?_
      rw [MvPolynomial.eval_eq_eval_mv_eval']
      exact hx₀
    have hp_const : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    have hc0_ne : ∀ y : Fin n → ℂ, MvPolynomial.eval y (p.coeff 0) ≠ 0 := fun y ↦ by
      have h1 := hne (Fin.cons 0 y)
      rw [MvPolynomial.eval_eq_eval_mv_eval'] at h1
      change Polynomial.eval 0 (Polynomial.map (MvPolynomial.eval y) p) ≠ 0 at h1
      rwa [hp_const, Polynomial.map_C, Polynomial.eval_C] at h1
    have hc0_eq := mvPolynomial_eq_C_of_forall_eval_ne_zero hc0_ne
    have hu_eq : u = MvPolynomial.C (MvPolynomial.eval 0 (p.coeff 0)) := by
      apply (MvPolynomial.finSuccEquiv ℂ n).injective
      change p = _
      rw [hp_const, hc0_eq]
      simp [MvPolynomial.finSuccEquiv_apply]
    have hev0 : MvPolynomial.eval 0 u = MvPolynomial.eval 0 (p.coeff 0) := by
      rw [hu_eq, MvPolynomial.eval_C]
    rwa [← hev0] at hu_eq

private lemma homogeneousComponent_totalDegree_ne_zero {n : ℕ} {p : MvPolynomial (Fin n) ℂ}
    (hp : p ≠ 0) : p.homogeneousComponent p.totalDegree ≠ 0 := by
  obtain ⟨α, hα_mem, hα_max⟩ := Finset.exists_mem_eq_sup p.support
    (MvPolynomial.support_nonempty.mpr hp) (fun s : Fin n →₀ ℕ ↦ s.sum fun _ e ↦ e)
  have hdeg : α.degree = p.totalDegree := by
    simpa [MvPolynomial.totalDegree, Finsupp.degree_eq_weight_one, Finsupp.weight_apply]
      using hα_max.symm
  intro h0
  exact MvPolynomial.mem_support_iff.mp hα_mem (by
    simpa [MvPolynomial.coeff_homogeneousComponent, hdeg] using
      congrArg (fun q : MvPolynomial (Fin n) ℂ ↦ q.coeff α) h0)

private lemma totalDegree_mul_of_ne_zero {n : ℕ} {p q : MvPolynomial (Fin n) ℂ}
    (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).totalDegree = p.totalDegree + q.totalDegree := by
  classical
  apply le_antisymm (MvPolynomial.totalDegree_mul p q)
  let dp := p.totalDegree
  let dq := q.totalDegree
  let P_top := p.homogeneousComponent dp
  let Q_top := q.homogeneousComponent dq
  have hprod_ne : P_top * Q_top ≠ 0 :=
    mul_ne_zero (homogeneousComponent_totalDegree_ne_zero hp)
      (homogeneousComponent_totalDegree_ne_zero hq)
  obtain ⟨α, hα_supp⟩ := MvPolynomial.support_nonempty.mpr hprod_ne
  have hα_coeff_ne : (P_top * Q_top).coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα_supp
  have hdeg_add : ∀ u v : Fin n →₀ ℕ, (u + v).degree = u.degree + v.degree := fun u v ↦ by
    simp [Finsupp.degree_eq_weight_one]
  have hα_deg : α.degree = dp + dq := by
    rw [MvPolynomial.coeff_mul] at hα_coeff_ne
    obtain ⟨uv, huv_mem, huv_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα_coeff_ne
    have h1 : P_top.coeff uv.1 ≠ 0 := left_ne_zero_of_mul huv_ne
    have h2 : Q_top.coeff uv.2 ≠ 0 := right_ne_zero_of_mul huv_ne
    rw [MvPolynomial.coeff_homogeneousComponent] at h1 h2
    have hd1 : uv.1.degree = dp := by by_contra h; simp [h] at h1
    have hd2 : uv.2.degree = dq := by by_contra h; simp [h] at h2
    rw [← Finset.mem_antidiagonal.mp huv_mem, hdeg_add, hd1, hd2]
  have hpq_coeff : (p * q).coeff α = (P_top * Q_top).coeff α := by
    rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun uv huv ↦ ?_
    have huv_sum : uv.1.degree + uv.2.degree = dp + dq := by
      rw [← hdeg_add, Finset.mem_antidiagonal.mp huv, hα_deg]
    dsimp [P_top, Q_top]
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
    by_cases hp_u : p.coeff uv.1 = 0
    · simp [hp_u]
    · by_cases hq_v : q.coeff uv.2 = 0
      · simp [hq_v]
      · have hle1 : uv.1.degree ≤ dp := by
          simpa [dp, Finsupp.degree_eq_weight_one, Finsupp.weight_apply] using
            MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hp_u)
        have hle2 : uv.2.degree ≤ dq := by
          simpa [dq, Finsupp.degree_eq_weight_one, Finsupp.weight_apply] using
            MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hq_v)
        have heq1 : uv.1.degree = dp := by omega
        have heq2 : uv.2.degree = dq := by omega
        simp [heq1, heq2]
  have hα_in_pq : α ∈ (p * q).support :=
    MvPolynomial.mem_support_iff.mpr (hpq_coeff ▸ hα_coeff_ne)
  have hle := MvPolynomial.le_totalDegree hα_in_pq
  have hdeg_eq : α.sum (fun _ e ↦ e) = α.degree := by
    simp [Finsupp.degree_eq_weight_one, Finsupp.weight_apply]
  omega

private lemma one_le_totalDegree_of_irreducible {n : ℕ} {r : MvPolynomial (Fin n) ℂ}
    (hr : Irreducible r) : 1 ≤ r.totalDegree := by
  by_contra hlt
  have hdeg0 : r.totalDegree = 0 := by omega
  let c : ℂ := MvPolynomial.constantCoeff r
  have hr_eq : r = MvPolynomial.C c := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
  have hc_ne : c ≠ 0 := by
    intro h0
    apply hr.ne_zero
    rw [hr_eq, h0, map_zero]
  have hunit : IsUnit r :=
    IsUnit.of_mul_eq_one (MvPolynomial.C c⁻¹)
      (by rw [hr_eq, ← map_mul, mul_inv_cancel₀ hc_ne, map_one])
  exact hr.not_isUnit hunit

private lemma dvd_of_coprime_of_mul_eq {n N : ℕ} :
    ∀ (k : ℕ) {A B : MvPolynomial (Fin n) ℂ} {P P' : Fin N → MvPolynomial (Fin n) ℂ},
      A ≠ 0 →
      A.totalDegree ≤ k →
      (∀ r : MvPolynomial (Fin n) ℂ, Irreducible r → r ∣ A → ¬ ∀ j, r ∣ P j) →
      (∀ j, P' j * A = P j * B) →
      A ∣ B
  | 0, A, _, _, _, hA0, hdeg, _, _ => by
    have hdeg0 : A.totalDegree = 0 := by omega
    let c : ℂ := MvPolynomial.constantCoeff A
    have hA_eq : A = MvPolynomial.C c := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
    have hc_ne : c ≠ 0 := fun h0 ↦ hA0 (by rw [hA_eq, h0, map_zero])
    exact (IsUnit.of_mul_eq_one (MvPolynomial.C c⁻¹)
      (by rw [hA_eq, ← map_mul, mul_inv_cancel₀ hc_ne, map_one])).dvd
  | k + 1, A, B, P, P', hA0, hdeg, hcop, hrel => by
    by_cases hunit : IsUnit A
    · exact hunit.dvd
    · obtain ⟨r, hr_irr, ⟨A₁, hA_eq⟩⟩ := WfDvdMonoid.exists_irreducible_factor hunit hA0
      have hr_prime : Prime r := UniqueFactorizationMonoid.irreducible_iff_prime.mp hr_irr
      have hr_ne : r ≠ 0 := hr_irr.ne_zero
      have hA₁_ne : A₁ ≠ 0 := fun h0 ↦ hA0 (by simp [hA_eq, h0])
      have hr_deg : 1 ≤ r.totalDegree := one_le_totalDegree_of_irreducible hr_irr
      have hdeg_A₁ : A₁.totalDegree ≤ k := by
        have hmul := totalDegree_mul_of_ne_zero hr_ne hA₁_ne
        rw [← hA_eq] at hmul
        omega
      have hnot_all := hcop r hr_irr ⟨A₁, hA_eq⟩
      push Not at hnot_all
      obtain ⟨j₀, hj₀⟩ := hnot_all
      have hr_dvd_prod : r ∣ P j₀ * B := by
        rw [← hrel j₀, hA_eq]
        exact ⟨P' j₀ * A₁, by ring⟩
      have hr_dvd_B : r ∣ B := (hr_prime.dvd_or_dvd hr_dvd_prod).resolve_left hj₀
      obtain ⟨B₁, hB_eq⟩ := hr_dvd_B
      have hrel₁ : ∀ j, P' j * A₁ = P j * B₁ := fun j ↦ by
        apply mul_left_cancel₀ hr_ne
        calc
          r * (P' j * A₁) = P' j * (r * A₁) := by ring
          _ = P' j * A := by rw [← hA_eq]
          _ = P j * B := hrel j
          _ = P j * (r * B₁) := by rw [hB_eq]
          _ = r * (P j * B₁) := by ring
      have hcop₁ : ∀ s : MvPolynomial (Fin n) ℂ, Irreducible s → s ∣ A₁ → ¬ ∀ j, s ∣ P j :=
        fun s hs hsA₁ ↦ hcop s hs (hsA₁.trans ⟨r, by rw [hA_eq, mul_comm]⟩)
      obtain ⟨C, hC⟩ := dvd_of_coprime_of_mul_eq k hA₁_ne hdeg_A₁ hcop₁ hrel₁
      exact ⟨C, by rw [hB_eq, hC, hA_eq, mul_assoc]⟩

private lemma exists_coprime_mvPolynomial_aux {n N : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin N)} :
    ∀ (k : ℕ) (P₀ : Fin N → MvPolynomial (Fin n) ℂ) (Q₀ : MvPolynomial (Fin n) ℂ),
      Q₀.totalDegree ≤ k →
      (∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
        MvPolynomial.eval (fun i ↦ z i) Q₀ ≠ 0) →
      (∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1, ∀ j,
        f z j = MvPolynomial.eval (fun i ↦ z i) (P₀ j) /
          MvPolynomial.eval (fun i ↦ z i) Q₀) →
      ∃ (P : Fin N → MvPolynomial (Fin n) ℂ) (Q : MvPolynomial (Fin n) ℂ),
        (∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
          MvPolynomial.eval (fun i ↦ z i) Q ≠ 0) ∧
        (∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1, ∀ j,
          f z j = MvPolynomial.eval (fun i ↦ z i) (P j) /
            MvPolynomial.eval (fun i ↦ z i) Q) ∧
        (∀ r : MvPolynomial (Fin n) ℂ, Irreducible r → r ∣ Q → ¬ ∀ j, r ∣ P j)
  | 0, P₀, Q₀, hdeg, hQ₀, hPQ₀ => by
    refine ⟨P₀, Q₀, hQ₀, hPQ₀, fun r hr ⟨Q₁, hQ_eq⟩ _ ↦ ?_⟩
    have hQ₀_ne : Q₀ ≠ 0 := fun h0 ↦ hQ₀ 0 (mem_ball_self zero_lt_one) (by simp [h0])
    have hr_ne : r ≠ 0 := hr.ne_zero
    have hQ₁_ne : Q₁ ≠ 0 := fun h0 ↦ hQ₀_ne (by simp [hQ_eq, h0])
    have hmul := totalDegree_mul_of_ne_zero hr_ne hQ₁_ne
    have hr_deg := one_le_totalDegree_of_irreducible hr
    rw [← hQ_eq] at hmul
    omega
  | k + 1, P₀, Q₀, hdeg, hQ₀, hPQ₀ => by
    classical
    by_cases hex : ∃ r : MvPolynomial (Fin n) ℂ, Irreducible r ∧ r ∣ Q₀ ∧ ∀ j, r ∣ P₀ j
    · obtain ⟨r, hr_irr, ⟨Q₁, hQ_eq⟩, hall⟩ := hex
      choose P₁ hP_eq using hall
      have hQ₀_ne : Q₀ ≠ 0 := fun h0 ↦ hQ₀ 0 (mem_ball_self zero_lt_one) (by simp [h0])
      have hr_ne : r ≠ 0 := hr_irr.ne_zero
      have hQ₁_ne : Q₁ ≠ 0 := fun h0 ↦ hQ₀_ne (by simp [hQ_eq, h0])
      have hdeg₁ : Q₁.totalDegree ≤ k := by
        have hmul := totalDegree_mul_of_ne_zero hr_ne hQ₁_ne
        have hr_deg := one_le_totalDegree_of_irreducible hr_irr
        rw [← hQ_eq] at hmul
        omega
      have hQ₁_ball : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
          MvPolynomial.eval (fun i ↦ z i) Q₁ ≠ 0 := fun z hz h0 ↦
        hQ₀ z hz (by simp [hQ_eq, h0])
      have hPQ₁ : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1, ∀ j,
          f z j = MvPolynomial.eval (fun i ↦ z i) (P₁ j) /
            MvPolynomial.eval (fun i ↦ z i) Q₁ := fun z hz j ↦ by
        have hrz : MvPolynomial.eval (fun i ↦ z i) r ≠ 0 := fun h0 ↦
          hQ₀ z hz (by simp [hQ_eq, h0])
        rw [hPQ₀ z hz j, hP_eq j, hQ_eq, map_mul, map_mul, mul_div_mul_left _ _ hrz]
      exact exists_coprime_mvPolynomial_aux k P₁ Q₁ hdeg₁ hQ₁_ball hPQ₁
    · exact ⟨P₀, Q₀, hQ₀, hPQ₀, fun r hr hrQ hall ↦ hex ⟨r, hr, hrQ, hall⟩⟩

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (g : ι → α → ℝ) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- **Reduced coprime polynomial representation, unitary invariance, and boundary norm law**:
for any rational proper ball map `f` without poles on `Metric.ball 0 1`, clearing common
irreducible factors and normalizing `Q(0) = 1` produces `(P, Q)` invariant under every
`U ∈ unitaryInvariantSubgroup f` and satisfying `∑ j, ‖P j (ζ)‖ ^ 2 = ‖Q(ζ)‖ ^ 2` on
`Metric.sphere 0 1`. -/
theorem exists_reduced_mvPolynomial_of_isRationalProperBallMap {n N : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin N)}
    (hf : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1))
    (hf_prop : IsProperMap (hf.restrict f (Metric.ball 0 1) (Metric.ball 0 1)))
    (hf_rat : IsRationalBallMapOn f (Metric.ball 0 1)) :
    ∃ (P : Fin N → MvPolynomial (Fin n) ℂ) (Q : MvPolynomial (Fin n) ℂ),
      MvPolynomial.eval 0 Q = 1 ∧
      (∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
        MvPolynomial.eval (fun i ↦ z i) Q ≠ 0) ∧
      (∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1, ∀ j,
        f z j = MvPolynomial.eval (fun i ↦ z i) (P j) /
          MvPolynomial.eval (fun i ↦ z i) Q) ∧
      (∀ r : MvPolynomial (Fin n) ℂ, Irreducible r → r ∣ Q → ¬ ∀ j, r ∣ P j) ∧
      (∀ U ∈ unitaryInvariantSubgroup f,
        MvPolynomial.aeval (unitaryMvPolySubst U) Q = Q ∧
          ∀ j, MvPolynomial.aeval (unitaryMvPolySubst U) (P j) = P j) ∧
      (∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
        ∑ j, ‖MvPolynomial.eval (fun i ↦ z i) (P j)‖ ^ 2 <
          ‖MvPolynomial.eval (fun i ↦ z i) Q‖ ^ 2) ∧
      (∀ ζ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        ∑ j, ‖MvPolynomial.eval (fun i ↦ ζ i) (P j)‖ ^ 2 =
          ‖MvPolynomial.eval (fun i ↦ ζ i) Q‖ ^ 2) := by
  rcases hf_rat with ⟨P₀, Q₀, hQ₀, hPQ₀⟩
  obtain ⟨P₁, Q₁, hQ₁, hPQ₁, hcop₁⟩ :=
    exists_coprime_mvPolynomial_aux Q₀.totalDegree P₀ Q₀ le_rfl hQ₀ hPQ₀
  have h0_ball : (0 : EuclideanSpace ℂ (Fin n)) ∈ Metric.ball 0 1 := mem_ball_self zero_lt_one
  let c₀ : ℂ := MvPolynomial.eval 0 Q₁
  have hc₀_ne : c₀ ≠ 0 := by simpa [c₀] using hQ₁ 0 h0_ball
  let Q : MvPolynomial (Fin n) ℂ := MvPolynomial.C c₀⁻¹ * Q₁
  let P : Fin N → MvPolynomial (Fin n) ℂ := fun j ↦ MvPolynomial.C c₀⁻¹ * P₁ j
  have hQ_at_zero : MvPolynomial.eval 0 Q = 1 := by
    dsimp only [Q]
    rw [map_mul, MvPolynomial.eval_C]
    exact inv_mul_cancel₀ hc₀_ne
  have hQ_ball : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
      MvPolynomial.eval (fun i ↦ z i) Q ≠ 0 := fun z hz ↦ by
    simp only [Q, map_mul, MvPolynomial.eval_C]
    exact mul_ne_zero (inv_ne_zero hc₀_ne) (hQ₁ z hz)
  have hPQ : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1, ∀ j,
      f z j = MvPolynomial.eval (fun i ↦ z i) (P j) / MvPolynomial.eval (fun i ↦ z i) Q :=
    fun z hz j ↦ by
      simp only [P, Q, map_mul, MvPolynomial.eval_C]
      rw [mul_div_mul_left _ _ (inv_ne_zero hc₀_ne)]
      exact hPQ₁ z hz j
  have hcop : ∀ r : MvPolynomial (Fin n) ℂ, Irreducible r → r ∣ Q → ¬ ∀ j, r ∣ P j := by
    intro r hr ⟨A, hA⟩ hall
    refine hcop₁ r hr ⟨MvPolynomial.C c₀ * A, ?_⟩ (fun j ↦ ?_)
    · calc
        Q₁ = MvPolynomial.C c₀ * (MvPolynomial.C c₀⁻¹ * Q₁) := by
          rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc₀_ne, map_one, one_mul]
        _ = MvPolynomial.C c₀ * (r * A) := by rw [← hA]
        _ = r * (MvPolynomial.C c₀ * A) := by ring
    · obtain ⟨B, hB⟩ := hall j
      refine ⟨MvPolynomial.C c₀ * B, ?_⟩
      calc
        P₁ j = MvPolynomial.C c₀ * (MvPolynomial.C c₀⁻¹ * P₁ j) := by
          rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc₀_ne, map_one, one_mul]
        _ = MvPolynomial.C c₀ * (r * B) := by rw [← hB]
        _ = r * (MvPolynomial.C c₀ * B) := by ring
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by simp [h0] at hQ_at_zero
  -- Step 1: Unitary invariance of Q and P j
  have hrel_U : ∀ U ∈ unitaryInvariantSubgroup f,
      Q ∣ MvPolynomial.aeval (unitaryMvPolySubst U) Q ∧
        ∀ j, MvPolynomial.aeval (unitaryMvPolySubst U) (P j) * Q =
          P j * MvPolynomial.aeval (unitaryMvPolySubst U) Q := by
    intro U hU
    have hpoly_eq : ∀ j, MvPolynomial.aeval (unitaryMvPolySubst U) (P j) * Q =
        P j * MvPolynomial.aeval (unitaryMvPolySubst U) Q := fun j ↦ by
      let r : ℝ := 1 / (2 * ((n : ℝ) + 1))
      have hr_pos : 0 < r := by positivity
      let circ : Set ℂ := (fun θ : ℝ ↦ (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) '' Set.univ
      have hcirc_unc : ¬ circ.Countable := by
        have h1 : ¬ ((fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ))) ''
            (Set.univ : Set ℝ)).Countable :=
          Complex.uncountable_image_exp_I_mul Set.not_countable_univ
        intro hcnt
        refine h1 (Set.MapsTo.countable_of_injOn (f := fun z ↦ (r : ℂ) * z)
          (fun z hz ↦ ?_) (mul_right_injective₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne')).injOn
          hcnt)
        rcases hz with ⟨θ, _, rfl⟩
        exact ⟨θ, trivial, rfl⟩
      have hdiff_zero : MvPolynomial.aeval (unitaryMvPolySubst U) (P j) * Q -
          P j * MvPolynomial.aeval (unitaryMvPolySubst U) Q = 0 := by
        refine MvPolynomial.eq_zero_of_uncountable_pi_eval_eq_zero (U := fun _ ↦ circ)
          (fun _ ↦ hcirc_unc) fun w hw ↦ ?_
        let z : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 w
        have hz_ball : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
          rw [mem_ball_zero_iff]
          have hnorm_coord : ∀ i : Fin n, ‖z i‖ = r := fun i ↦ by
            rcases Set.mem_univ_pi.mp hw i with ⟨θ, _, hθ⟩
            change ‖w i‖ = r
            rw [← hθ, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
              mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
          have hsq : ‖z‖ ^ 2 < 1 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp_rw [hnorm_coord]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hnr : (n : ℝ) * r < 1 / 2 := by
              dsimp [r]
              rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
              linarith
            have hr_lt1 : r < 1 := by
              dsimp [r]
              rw [div_lt_one (by positivity)]
              linarith
            nlinarith
          nlinarith [norm_nonneg z]
        have hfU : f (unitaryLinearIsometryEquiv U z) = f z :=
          mem_unitaryInvariantSubgroup_iff.mp hU z hz_ball
        have hfz_j := congrArg (fun v : EuclideanSpace ℂ (Fin N) ↦ v j) hfU
        have hQUz : MvPolynomial.eval (fun i ↦ unitaryLinearIsometryEquiv U z i) Q ≠ 0 :=
          hQ_ball _ (mapsTo_unitaryLinearIsometryEquiv_ball U hz_ball)
        have hQz : MvPolynomial.eval (fun i ↦ z i) Q ≠ 0 := hQ_ball z hz_ball
        rw [hPQ _ (mapsTo_unitaryLinearIsometryEquiv_ball U hz_ball) j,
          hPQ z hz_ball j, div_eq_div_iff hQUz hQz] at hfz_j
        change MvPolynomial.eval (fun i ↦ z i) _ = 0
        simp only [map_sub, map_mul, eval_aeval_unitaryMvPolySubst]
        exact sub_eq_zero.mpr hfz_j
      exact sub_eq_zero.mp hdiff_zero
    exact ⟨dvd_of_coprime_of_mul_eq Q.totalDegree hQ_ne le_rfl hcop hpoly_eq, hpoly_eq⟩
  have hinv_U : ∀ U ∈ unitaryInvariantSubgroup f,
      MvPolynomial.aeval (unitaryMvPolySubst U) Q = Q ∧
        ∀ j, MvPolynomial.aeval (unitaryMvPolySubst U) (P j) = P j := by
    intro U hU
    obtain ⟨⟨u, hu⟩, hpoly_eq⟩ := hrel_U U hU
    obtain ⟨⟨v, hv⟩, _⟩ := hrel_U U⁻¹ ((unitaryInvariantSubgroup f).inv_mem hU)
    have hvu : Q = MvPolynomial.aeval (unitaryMvPolySubst U) Q *
        MvPolynomial.aeval (unitaryMvPolySubst U) v := by
      have h1 := congrArg (MvPolynomial.aeval (unitaryMvPolySubst U)) hv
      rwa [aeval_unitaryMvPolySubst_comp, inv_mul_cancel, aeval_unitaryMvPolySubst_one,
        map_mul] at h1
    have huv_one : u * MvPolynomial.aeval (unitaryMvPolySubst U) v = 1 := by
      apply mul_left_cancel₀ hQ_ne
      calc
        Q * (u * MvPolynomial.aeval (unitaryMvPolySubst U) v)
          = (Q * u) * MvPolynomial.aeval (unitaryMvPolySubst U) v := by ring
        _ = Q := by rw [← hu, ← hvu]
        _ = Q * 1 := (mul_one Q).symm
    have hu_nz : ∀ x : Fin n → ℂ, MvPolynomial.eval x u ≠ 0 := fun x hx0 ↦ by
      have h1 := congrArg (MvPolynomial.eval x) huv_one
      simp [hx0] at h1
    have hu_const : u = MvPolynomial.C (MvPolynomial.eval 0 u) :=
      mvPolynomial_eq_C_of_forall_eval_ne_zero hu_nz
    have hu0 : MvPolynomial.eval 0 u = 1 := by
      have hevU0 : MvPolynomial.eval (0 : Fin n → ℂ)
          (MvPolynomial.aeval (unitaryMvPolySubst U) Q) = MvPolynomial.eval 0 Q := by
        simpa using eval_aeval_unitaryMvPolySubst U 0 Q
      have h1 : MvPolynomial.eval 0 (MvPolynomial.aeval (unitaryMvPolySubst U) Q) =
          MvPolynomial.eval 0 Q * MvPolynomial.eval 0 u := by
        rw [hu, map_mul]
      rw [hevU0, hQ_at_zero, one_mul] at h1
      exact h1.symm
    have hQU_eq : MvPolynomial.aeval (unitaryMvPolySubst U) Q = Q := by
      rw [hu, hu_const, hu0, map_one, mul_one]
    refine ⟨hQU_eq, fun j ↦ ?_⟩
    have hj := hpoly_eq j
    rw [hQU_eq] at hj
    exact mul_right_cancel₀ hQ_ne hj
  -- Step 2: Open ball strict inequality and sphere norm equality
  have hball_lt : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
      ∑ j, ‖MvPolynomial.eval (fun i ↦ z i) (P j)‖ ^ 2 <
        ‖MvPolynomial.eval (fun i ↦ z i) Q‖ ^ 2 := by
    intro z hz
    have hfz : ‖f z‖ < 1 := mem_ball_zero_iff.mp (hf hz)
    have hfz_sq : ‖f z‖ ^ 2 < 1 := by nlinarith [norm_nonneg (f z)]
    rw [EuclideanSpace.norm_sq_eq] at hfz_sq
    have hQz : MvPolynomial.eval (fun i ↦ z i) Q ≠ 0 := hQ_ball z hz
    have hQpos : 0 < ‖MvPolynomial.eval (fun i ↦ z i) Q‖ ^ 2 :=
      pow_pos (norm_pos_iff.mpr hQz) 2
    have hsum_eq : (∑ j, ‖f z j‖ ^ 2) * ‖MvPolynomial.eval (fun i ↦ z i) Q‖ ^ 2 =
        ∑ j, ‖MvPolynomial.eval (fun i ↦ z i) (P j)‖ ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hPQ z hz j, norm_div, div_pow, div_mul_cancel₀ _ hQpos.ne']
    nlinarith
  have hsphere_eq : ∀ ζ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      ∑ j, ‖MvPolynomial.eval (fun i ↦ ζ i) (P j)‖ ^ 2 =
        ‖MvPolynomial.eval (fun i ↦ ζ i) Q‖ ^ 2 := by
    intro ζ hζ
    have hζ_norm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
    have : Nontrivial (EuclideanSpace ℂ (Fin n)) :=
      ⟨ζ, 0, fun h0 ↦ by simp [h0] at hζ_norm⟩
    have hcont_P : Continuous (fun z : EuclideanSpace ℂ (Fin n) ↦
        ∑ j, ‖MvPolynomial.eval (fun i ↦ z i) (P j)‖ ^ 2) :=
      continuous_sum_finset Finset.univ _ fun j _ ↦
        ((differentiable_eval_mvPolynomial (P j)).continuous.norm).pow 2
    have hcont_Q : Continuous (fun z : EuclideanSpace ℂ (Fin n) ↦
        ‖MvPolynomial.eval (fun i ↦ z i) Q‖ ^ 2) :=
      ((differentiable_eval_mvPolynomial Q).continuous.norm).pow 2
    have hle_cb : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) 1,
        ∑ j, ‖MvPolynomial.eval (fun i ↦ z i) (P j)‖ ^ 2 ≤
          ‖MvPolynomial.eval (fun i ↦ z i) Q‖ ^ 2 := by
      rw [← closure_ball (0 : EuclideanSpace ℂ (Fin n)) one_ne_zero]
      exact closure_minimal (fun z hz ↦ (hball_lt z hz).le) (isClosed_le hcont_P hcont_Q)
    have hle_ζ : ∑ j, ‖MvPolynomial.eval (fun i ↦ ζ i) (P j)‖ ^ 2 ≤
        ‖MvPolynomial.eval (fun i ↦ ζ i) Q‖ ^ 2 :=
      hle_cb ζ (sphere_subset_closedBall hζ)
    by_cases hQζ : MvPolynomial.eval (fun i ↦ ζ i) Q = 0
    · have h0 : ‖MvPolynomial.eval (fun i ↦ ζ i) Q‖ ^ 2 = 0 := by simp [hQζ]
      have hnn : 0 ≤ ∑ j, ‖MvPolynomial.eval (fun i ↦ ζ i) (P j)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    · apply le_antisymm hle_ζ
      by_contra! hlt_ζ
      let w : EuclideanSpace ℂ (Fin N) :=
        WithLp.toLp 2 (fun j ↦ MvPolynomial.eval (fun i ↦ ζ i) (P j) /
          MvPolynomial.eval (fun i ↦ ζ i) Q)
      have hw_sq : ‖w‖ ^ 2 < 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hQpos : 0 < ‖MvPolynomial.eval (fun i ↦ ζ i) Q‖ ^ 2 :=
          pow_pos (norm_pos_iff.mpr hQζ) 2
        have hsum : ∑ j : Fin N, ‖w j‖ ^ 2 =
            (∑ j, ‖MvPolynomial.eval (fun i ↦ ζ i) (P j)‖ ^ 2) /
              ‖MvPolynomial.eval (fun i ↦ ζ i) Q‖ ^ 2 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          change ‖MvPolynomial.eval (fun i ↦ ζ i) (P j) /
            MvPolynomial.eval (fun i ↦ ζ i) Q‖ ^ 2 = _
          rw [norm_div, div_pow]
        rw [hsum, div_lt_one hQpos]
        exact hlt_ζ
      have hw_lt : ‖w‖ < 1 := by nlinarith [norm_nonneg w]
      let ρ : ℝ := (‖w‖ + 1) / 2
      have hρ_gt : ‖w‖ < ρ := by dsimp [ρ]; linarith
      have hρ_lt1 : ρ < 1 := by dsimp [ρ]; linarith
      let tSeq : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
      let zSeq : ℕ → EuclideanSpace ℂ (Fin n) := fun k ↦ (tSeq k : ℂ) • ζ
      have hζ_norm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
      have hzSeq_ball : ∀ k : ℕ, zSeq k ∈ Metric.ball 0 1 := fun k ↦ by
        have hk_nn : 0 ≤ tSeq k := by
          dsimp [tSeq]
          have : 1 / ((k : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
          linarith
        have hk_lt1 : tSeq k < 1 := sub_lt_self 1 (by positivity)
        rw [mem_ball_zero_iff]
        dsimp only [zSeq]
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hk_nn, hζ_norm, mul_one]
        exact hk_lt1
      have hzSeq_tend : Tendsto zSeq atTop (𝓝 ζ) := by
        have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
            dsimp [Function.comp_def]; push_cast; ring
        have ht : Tendsto tSeq atTop (𝓝 1) := by
          simpa [tSeq] using tendsto_const_nhds.sub h1
        have h2 : Tendsto (fun k : ℕ ↦ (tSeq k : ℂ)) atTop (𝓝 1) :=
          (Complex.continuous_ofReal.tendsto 1).comp ht
        simpa [zSeq, one_smul] using h2.smul_const ζ
      have hfSeq_tend : Tendsto (fun k ↦ f (zSeq k)) atTop (𝓝 w) := by
        have hpi : Tendsto (fun k : ℕ ↦ (f (zSeq k)).ofLp) atTop (𝓝 w.ofLp) := by
          rw [tendsto_pi_nhds]
          intro j
          have hP_t := ((differentiable_eval_mvPolynomial (P j)).continuous.tendsto
            ζ).comp hzSeq_tend
          have hQ_t := ((differentiable_eval_mvPolynomial Q).continuous.tendsto
            ζ).comp hzSeq_tend
          exact (hP_t.div hQ_t hQζ).congr'
            (Eventually.of_forall fun k ↦ (hPQ (zSeq k) (hzSeq_ball k) j).symm)
        exact ((PiLp.continuous_toLp 2 (fun _ : Fin N ↦ ℂ)).tendsto w.ofLp).comp hpi
      have hev_cb : ∀ᶠ k in atTop, f (zSeq k) ∈ Metric.closedBall 0 ρ := by
        have hopen : Metric.ball (0 : EuclideanSpace ℂ (Fin N)) ρ ∈ 𝓝 w :=
          isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hρ_gt)
        exact (hfSeq_tend.eventually hopen).mono fun k hk ↦ ball_subset_closedBall hk
      let B_N : Set (EuclideanSpace ℂ (Fin N)) := Metric.ball 0 1
      let K_amb : Set (EuclideanSpace ℂ (Fin N)) := Metric.closedBall 0 ρ
      have hK_sub : K_amb ⊆ B_N := closedBall_subset_ball hρ_lt1
      let K_sub : Set ↥B_N := Subtype.val ⁻¹' K_amb
      have himg_K : Subtype.val '' K_sub = K_amb := by
        ext y
        exact ⟨fun ⟨_, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨⟨y, hK_sub hy⟩, hy, rfl⟩⟩
      have hK_compact : IsCompact K_sub :=
        Topology.IsInducing.subtypeVal.isCompact_iff.mpr
          (himg_K ▸ isCompact_closedBall (0 : EuclideanSpace ℂ (Fin N)) ρ)
      let F := hf.restrict f (Metric.ball 0 1) B_N
      have hL_compact : IsCompact (Subtype.val '' (F ⁻¹' K_sub)) :=
        (hf_prop.isCompact_preimage hK_compact).image continuous_subtype_val
      have hev_L : ∀ᶠ k in atTop, zSeq k ∈ Subtype.val '' (F ⁻¹' K_sub) :=
        hev_cb.mono fun k hk ↦ ⟨⟨zSeq k, hzSeq_ball k⟩, hk, rfl⟩
      have hζ_mem : ζ ∈ Subtype.val '' (F ⁻¹' K_sub) :=
        hL_compact.isClosed.mem_of_tendsto hzSeq_tend hev_L
      rcases hζ_mem with ⟨⟨z', hz'_ball⟩, _, rfl⟩
      have hz'_lt : ‖z'‖ < 1 := mem_ball_zero_iff.mp hz'_ball
      linarith
  exact ⟨P, Q, hQ_at_zero, hQ_ball, hPQ, hcop, hinv_U, hball_lt, hsphere_eq⟩

end ReducedRepresentation

/-! ### 3. Complexified sphere polarization in arbitrary dimension -/

section SpherePolarization

/-- Coefficientwise complex conjugation on `MvPolynomial σ ℂ`. -/
noncomputable def conjMvPolynomial {σ : Type*} (p : MvPolynomial σ ℂ) : MvPolynomial σ ℂ :=
  MvPolynomial.map (starRingEnd ℂ) p

/-- Each coefficient of `conjMvPolynomial p` is the complex conjugate of that of `p`. -/
@[simp]
theorem coeff_conjMvPolynomial {σ : Type*} (p : MvPolynomial σ ℂ) (s : σ →₀ ℕ) :
    (conjMvPolynomial p).coeff s = star (p.coeff s) := by
  exact MvPolynomial.coeff_map (starRingEnd ℂ) p s

/-- `conjMvPolynomial` preserves the monomial support of `p`. -/
@[simp]
theorem support_conjMvPolynomial {σ : Type*} (p : MvPolynomial σ ℂ) :
    (conjMvPolynomial p).support = p.support := by
  ext s
  simp [MvPolynomial.mem_support_iff, coeff_conjMvPolynomial]

/-- `conjMvPolynomial` does not increase `totalDegree`. -/
theorem totalDegree_conjMvPolynomial_le {σ : Type*} (p : MvPolynomial σ ℂ) :
    (conjMvPolynomial p).totalDegree ≤ p.totalDegree := by
  simp only [MvPolynomial.totalDegree, support_conjMvPolynomial, le_rfl]

/-- Evaluating `conjMvPolynomial p` at `star z` equals `star (p.eval z)`. -/
theorem eval_conjMvPolynomial {σ : Type*} (p : MvPolynomial σ ℂ) (z : σ → ℂ) :
    MvPolynomial.eval (fun i ↦ star (z i)) (conjMvPolynomial p) =
      star (MvPolynomial.eval z p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [conjMvPolynomial]
  | add p q hp hq =>
    unfold conjMvPolynomial at hp hq ⊢
    rw [map_add, map_add, map_add, star_add, hp, hq]
  | mul_X p i hp =>
    unfold conjMvPolynomial at hp ⊢
    rw [map_mul, map_mul, map_mul, MvPolynomial.map_X, MvPolynomial.eval_X, MvPolynomial.eval_X,
      star_mul', hp]

/-- The polarized defect polynomial
`Q(z) Q̄(ξ) - ∑ j, P_j(z) P̄_j(ξ)` in `MvPolynomial (Fin n ⊕ Fin n) ℂ`, where `Sum.inl i`
corresponds to `z_i` and `Sum.inr i` corresponds to `ξ_i`. -/
noncomputable def ballDefectPoly {n N : ℕ}
    (P : Fin N → MvPolynomial (Fin n) ℂ) (Q : MvPolynomial (Fin n) ℂ) :
    MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  MvPolynomial.rename Sum.inl Q * MvPolynomial.rename Sum.inr (conjMvPolynomial Q) -
    ∑ j : Fin N,
      MvPolynomial.rename Sum.inl (P j) * MvPolynomial.rename Sum.inr (conjMvPolynomial (P j))

/-- Image of `ballDefectPoly P Q` under any `ℂ`-algebra homomorphism. -/
@[simp]
theorem algHom_ballDefectPoly {n N : ℕ} {A : Type*} [CommRing A] [Algebra ℂ A]
    (φ : MvPolynomial (Fin n ⊕ Fin n) ℂ →ₐ[ℂ] A)
    (P : Fin N → MvPolynomial (Fin n) ℂ) (Q : MvPolynomial (Fin n) ℂ) :
    φ (ballDefectPoly P Q) =
      φ (MvPolynomial.rename Sum.inl Q) * φ (MvPolynomial.rename Sum.inr (conjMvPolynomial Q)) -
        ∑ j : Fin N,
          φ (MvPolynomial.rename Sum.inl (P j)) *
            φ (MvPolynomial.rename Sum.inr (conjMvPolynomial (P j))) := by
  unfold ballDefectPoly
  rw [map_sub, map_mul, map_sum]
  simp only [map_mul]

/-- Pointwise evaluation of `ballDefectPoly P Q` on `Fin n ⊕ Fin n → ℂ`. -/
@[simp]
theorem eval_ballDefectPoly {n N : ℕ} (w : Fin n ⊕ Fin n → ℂ)
    (P : Fin N → MvPolynomial (Fin n) ℂ) (Q : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.eval w (ballDefectPoly P Q) =
      MvPolynomial.eval (fun i ↦ w (Sum.inl i)) Q *
          MvPolynomial.eval (fun i ↦ w (Sum.inr i)) (conjMvPolynomial Q) -
        ∑ j : Fin N,
          MvPolynomial.eval (fun i ↦ w (Sum.inl i)) (P j) *
            MvPolynomial.eval (fun i ↦ w (Sum.inr i)) (conjMvPolynomial (P j)) := by
  unfold ballDefectPoly
  simp [MvPolynomial.eval_rename, Function.comp_def]

private lemma totalDegree_sub_le {σ : Type*} (a b : MvPolynomial σ ℂ) :
    (a - b).totalDegree ≤ max a.totalDegree b.totalDegree := by
  have hsub : a - b = a + (-1 : ℂ) • b := by rw [neg_one_smul, sub_eq_add_neg]
  rw [hsub]
  exact (MvPolynomial.totalDegree_add _ _).trans
    (max_le_max le_rfl (MvPolynomial.totalDegree_smul_le (-1 : ℂ) b))

/-- Total degree bound on `ballDefectPoly P Q`. -/
theorem totalDegree_ballDefectPoly_le {n N : ℕ}
    (P : Fin N → MvPolynomial (Fin n) ℂ) (Q : MvPolynomial (Fin n) ℂ) :
    (ballDefectPoly P Q).totalDegree ≤
      2 * max Q.totalDegree (Finset.univ.sup fun j ↦ (P j).totalDegree) := by
  classical
  let M : ℕ := max Q.totalDegree (Finset.univ.sup fun j ↦ (P j).totalDegree)
  unfold ballDefectPoly
  refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 := MvPolynomial.totalDegree_rename_le (Sum.inl : Fin n → Fin n ⊕ Fin n) Q
    have h2 := (MvPolynomial.totalDegree_rename_le (Sum.inr : Fin n → Fin n ⊕ Fin n)
      (conjMvPolynomial Q)).trans (totalDegree_conjMvPolynomial_le Q)
    have hQM : Q.totalDegree ≤ M := le_max_left _ _
    omega
  · refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 := MvPolynomial.totalDegree_rename_le (Sum.inl : Fin n → Fin n ⊕ Fin n) (P j)
    have h2 := (MvPolynomial.totalDegree_rename_le (Sum.inr : Fin n → Fin n ⊕ Fin n)
      (conjMvPolynomial (P j))).trans (totalDegree_conjMvPolynomial_le (P j))
    have hPM : (P j).totalDegree ≤ M :=
      le_trans (Finset.le_sup (f := fun k ↦ (P k).totalDegree) (Finset.mem_univ j))
        (le_max_right _ _)
    omega

private lemma poly_eq_zero_of_infinite {p : ℂ[X]} {S : Set ℂ} (hS : S.Infinite)
    (hp : ∀ x ∈ S, p.eval x = 0) : p = 0 := by
  classical
  by_contra hp0
  exact hS ((p.roots.toFinset.finite_toSet).subset fun x hx ↦
    Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp0).mpr (hp x hx))))

private lemma infinite_unit_circle : ({u : ℂ | ‖u‖ = 1} : Set ℂ).Infinite := by
  intro hfin
  have hunc : ¬ ((fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ))) ''
      (Set.univ : Set ℝ)).Countable :=
    Complex.uncountable_image_exp_I_mul Set.not_countable_univ
  refine hunc (hfin.countable.mono ?_)
  rintro _ ⟨θ, _, rfl⟩
  simp [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

private lemma mvPoly2_eq_zero_of_circle_scale {r₀ : ℝ} (hr₀ : 0 < r₀)
    {g : MvPolynomial (Fin 2) ℂ}
    (hg : ∀ r : ℝ, 0 < r → r < r₀ → ∀ u : ℂ, ‖u‖ = 1 →
      MvPolynomial.eval ![(r : ℂ) * u, (r : ℂ) * star u] g = 0) :
    g = 0 := by
  classical
  ext m
  change g.coeff m = 0
  let d : ℕ := m 0 + m 1
  have hhom_zero : ∀ u : ℂ, ‖u‖ = 1 →
      ∑ s ∈ g.support with d = s 0 + s 1, g.coeff s * u ^ s 0 * (star u) ^ s 1 = 0 := by
    intro u hu
    let sub_u : Fin 2 → ℂ[X] :=
      ![Polynomial.C u * Polynomial.X, Polynomial.C (star u) * Polynomial.X]
    let q_u : ℂ[X] := MvPolynomial.aeval sub_u g
    have hq_zero : q_u = 0 := by
      refine poly_eq_zero_of_infinite
        (S := (fun r : ℝ ↦ (r : ℂ)) '' Set.Ioo (0 : ℝ) r₀)
        ((Set.Ioo_infinite hr₀).image Complex.ofReal_injective.injOn) ?_
      rintro _ ⟨r, ⟨hr0, hr1⟩, rfl⟩
      dsimp only [q_u]
      rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply]
      have hcomp : (Polynomial.aeval (r : ℂ)).comp (MvPolynomial.aeval sub_u) =
          MvPolynomial.aeval ![(r : ℂ) * u, (r : ℂ) * star u] := by
        ext i
        fin_cases i
        · simp [sub_u, mul_comm u]
        · simp [sub_u]; ring
      rw [hcomp]
      exact hg r hr0 hr1 u hu
    have hcoeff_d : q_u.coeff d = 0 := by simp [hq_zero]
    have hq_sum : q_u = ∑ s ∈ g.support,
        Polynomial.C (g.coeff s * u ^ s 0 * (star u) ^ s 1) * Polynomial.X ^ (s 0 + s 1) := by
      dsimp only [q_u]
      conv_lhs => rw [g.as_sum, map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod, Fin.prod_univ_two,
        map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      change Polynomial.C (g.coeff s) *
          ((Polynomial.C u * Polynomial.X) ^ s 0 * (Polynomial.C (star u) * Polynomial.X) ^ s 1) = _
      simp only [mul_pow, Polynomial.C_mul, Polynomial.C_pow, pow_add]; ring
    rw [hq_sum, Polynomial.finsetSum_coeff] at hcoeff_d
    simp_rw [Polynomial.coeff_C_mul_X_pow] at hcoeff_d
    rwa [← Finset.sum_filter] at hcoeff_d
  let P_ang : ℂ[X] :=
    ∑ s ∈ g.support with d = s 0 + s 1, Polynomial.C (g.coeff s) * Polynomial.X ^ s 0
  have hP_ang_zero : P_ang = 0 := by
    let S_exp : Set ℂ := (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ))) '' Set.univ
    have hS_inf : S_exp.Infinite := fun hfin ↦
      Complex.uncountable_image_exp_I_mul Set.not_countable_univ hfin.countable
    refine poly_eq_zero_of_infinite hS_inf fun w hw ↦ ?_
    rcases hw with ⟨θ, _, rfl⟩
    let u : ℂ := Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
    have hu : ‖u‖ = 1 := by dsimp [u]; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    have hu_sq : u ^ 2 = Complex.exp (Complex.I * (θ : ℂ)) := by
      dsimp [u]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hu_star : star u * u = 1 := by
      change (starRingEnd ℂ) u * u = 1
      rw [Complex.conj_mul', hu, Complex.ofReal_one, one_pow]
    have hsum0 := congrArg (· * u ^ d) (hhom_zero u hu)
    simp only [zero_mul, Finset.sum_mul] at hsum0
    dsimp only [P_ang]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom]
    rw [← hsum0]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hd_eq : d = s 0 + s 1 := (Finset.mem_filter.mp hs).2
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      ← hu_sq, hd_eq, pow_add]
    calc
      g.coeff s * (u ^ 2) ^ s 0
        = g.coeff s * (u ^ s 0 * ((star u * u) ^ s 1 * u ^ s 0)) := by
          rw [hu_star, one_pow, one_mul]; ring
      _ = g.coeff s * u ^ s 0 * star u ^ s 1 * (u ^ s 0 * u ^ s 1) := by rw [mul_pow]; ring
  have hcoeff_m0 : P_ang.coeff (m 0) = 0 := by simp [hP_ang_zero]
  dsimp only [P_ang] at hcoeff_m0
  rw [Polynomial.finsetSum_coeff] at hcoeff_m0
  simp_rw [Polynomial.coeff_C_mul_X_pow] at hcoeff_m0
  by_cases hm_mem : m ∈ g.support
  · have hm_filt : m ∈ g.support.filter (fun s ↦ d = s 0 + s 1) :=
      Finset.mem_filter.mpr ⟨hm_mem, rfl⟩
    rw [Finset.sum_eq_single m] at hcoeff_m0
    · simpa using hcoeff_m0
    · intro s hs hsm
      have hd_eq : d = s 0 + s 1 := (Finset.mem_filter.mp hs).2
      have hne0 : s 0 ≠ m 0 := fun h0 ↦ hsm <| by
        ext i
        fin_cases i
        · exact h0
        · change s 1 = m 1; dsimp [d] at hd_eq; omega
      simp [hne0.symm]
    · intro hnm; exact False.elim (hnm hm_filt)
  · exact MvPolynomial.notMem_support_iff.mp hm_mem

private lemma mvPoly_sum_eq_zero_of_polydisc :
    ∀ {m : ℕ} {r₀ : ℝ}, 0 < r₀ → ∀ {g : MvPolynomial (Fin m ⊕ Fin m) ℂ},
      (∀ z : Fin m → ℂ, (∀ i, ‖z i‖ < r₀) →
        MvPolynomial.eval (Sum.elim z (fun i ↦ star (z i))) g = 0) →
      g = 0
  | 0, _, _, g, hg => by
    have h0 := hg Fin.elim0 (fun i ↦ Fin.elim0 i)
    rw [MvPolynomial.eq_C_of_isEmpty g] at h0 ⊢
    simp only [MvPolynomial.eval_C] at h0
    simp [h0]
  | m + 1, r₀, hr₀, g, hg => by
    let e : Fin (m + 1) ⊕ Fin (m + 1) ≃ Fin 2 ⊕ (Fin m ⊕ Fin m) :=
      { toFun := Sum.elim
          (Fin.cases (Sum.inl 0) (fun j ↦ Sum.inr (Sum.inl j)))
          (Fin.cases (Sum.inl 1) (fun j ↦ Sum.inr (Sum.inr j)))
        invFun := Sum.elim
          (Fin.cases (Sum.inl 0) (fun _ ↦ Sum.inr 0))
          (Sum.elim (fun j ↦ Sum.inl j.succ) (fun j ↦ Sum.inr j.succ))
        left_inv := by rintro (i | i) <;> refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl
        right_inv := by
          rintro (k | (j | j))
          · fin_cases k <;> rfl
          · rfl
          · rfl }
    let G : MvPolynomial (Fin 2) (MvPolynomial (Fin m ⊕ Fin m) ℂ) :=
      MvPolynomial.sumAlgEquiv ℂ (Fin 2) (Fin m ⊕ Fin m) (MvPolynomial.rename e g)
    suffices hG : G = 0 by
      have hren : MvPolynomial.rename e g = 0 :=
        (MvPolynomial.sumAlgEquiv ℂ (Fin 2) (Fin m ⊕ Fin m)).injective (by simpa [G] using hG)
      exact (MvPolynomial.renameEquiv ℂ e).injective (by simpa using hren)
    apply MvPolynomial.ext
    intro α
    change G.coeff α = 0
    refine mvPoly_sum_eq_zero_of_polydisc hr₀ fun z hz ↦ ?_
    let evZ : MvPolynomial (Fin m ⊕ Fin m) ℂ →ₐ[ℂ] ℂ :=
      MvPolynomial.aeval (Sum.elim z (fun j ↦ star (z j)))
    let h_z : MvPolynomial (Fin 2) ℂ := MvPolynomial.mapAlgHom evZ G
    have hh_zero : h_z = 0 := by
      refine mvPoly2_eq_zero_of_circle_scale hr₀ fun r hr_pos hr_lt u hu ↦ ?_
      let z_full : Fin (m + 1) → ℂ := Fin.cons ((r : ℂ) * u) z
      have hz_full : ∀ i : Fin (m + 1), ‖z_full i‖ < r₀ := fun i ↦ by
        refine Fin.cases ?_ (fun j ↦ hz j) i
        change ‖(r : ℂ) * u‖ < r₀
        rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
        exact hr_lt
      have hcomp :
          (MvPolynomial.aeval ![(r : ℂ) * u, (r : ℂ) * star u]).comp
            (((MvPolynomial.mapAlgHom evZ).comp
              (MvPolynomial.sumAlgEquiv ℂ (Fin 2) (Fin m ⊕ Fin m)).toAlgHom).comp
                (MvPolynomial.rename e)) =
            MvPolynomial.aeval (Sum.elim z_full (fun i ↦ star (z_full i))) := by
        apply MvPolynomial.algHom_ext
        rintro (i | i) <;> refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [e, evZ, z_full]
      have hval := DFunLike.congr_fun hcomp g
      exact hval.trans (hg z_full hz_full)
    have hcoeff := congrArg (fun p : MvPolynomial (Fin 2) ℂ ↦ p.coeff α) hh_zero
    change (MvPolynomial.map evZ.toRingHom G).coeff α = 0 at hcoeff
    rwa [MvPolynomial.coeff_map] at hcoeff

private lemma dvd_X_sub_killX {σ : Type*} [DecidableEq σ] (v₀ : σ) (F : MvPolynomial σ ℂ) :
    MvPolynomial.X v₀ ∣
      F - MvPolynomial.aeval (fun v ↦ if v = v₀ then (0 : MvPolynomial σ ℂ) else MvPolynomial.X v)
        F := by
  let sub0 : σ → MvPolynomial σ ℂ := fun v ↦ if v = v₀ then 0 else MvPolynomial.X v
  change MvPolynomial.X v₀ ∣ F - MvPolynomial.aeval sub0 F
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    rw [map_add, show p + q - (MvPolynomial.aeval sub0 p + MvPolynomial.aeval sub0 q) =
      (p - MvPolynomial.aeval sub0 p) + (q - MvPolynomial.aeval sub0 q) by ring]
    exact dvd_add hp hq
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.aeval_X]
    by_cases hi : i = v₀
    · subst hi; simp only [sub0, ↓reduceIte, mul_zero, sub_zero]; exact ⟨p, mul_comm _ _⟩
    · simp only [sub0, hi, ↓reduceIte]; rw [← sub_mul]; exact hp.mul_right _

private lemma dvd_of_X_inl_zero_pow_mul_dvd {m : ℕ} :
    ∀ (k : ℕ) {H : MvPolynomial (Fin (m + 1) ⊕ Fin (m + 1)) ℂ},
      (1 - ∑ i : Fin (m + 1), MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i)) ∣
        MvPolynomial.X (Sum.inl 0) ^ k * H →
      (1 - ∑ i : Fin (m + 1), MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i)) ∣ H
  | 0, _, hdvd => by simpa using hdvd
  | k + 1, H, ⟨G, hG⟩ => by
    let L : MvPolynomial (Fin (m + 1) ⊕ Fin (m + 1)) ℂ :=
      1 - ∑ i : Fin (m + 1), MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i)
    let sub0 : Fin (m + 1) ⊕ Fin (m + 1) → MvPolynomial (Fin (m + 1) ⊕ Fin (m + 1)) ℂ :=
      fun v ↦ if v = Sum.inl 0 then 0 else MvPolynomial.X v
    let π := MvPolynomial.aeval (R := ℂ) sub0
    have hπ := congrArg π hG
    have hπ_lhs : π (MvPolynomial.X (Sum.inl 0) ^ (k + 1) * H) = 0 := by
      rw [map_mul, map_pow, show π (MvPolynomial.X (Sum.inl 0)) = 0 by simp [π, sub0],
        zero_pow (Nat.succ_ne_zero k), zero_mul]
    have hπ_L_ne : π L ≠ 0 := by
      intro h0
      have hev := congrArg (MvPolynomial.eval 0) h0
      have hπ_ev : MvPolynomial.eval 0 (π L) = 1 := by
        dsimp only [π, L]
        rw [eval_aeval_eq,
          show (fun v ↦ MvPolynomial.eval 0 (sub0 v)) = 0 from
            funext fun v ↦ by dsimp [sub0]; split_ifs <;> simp]
        simp
      rw [hπ_ev, map_zero] at hev
      exact one_ne_zero hev
    rw [hπ_lhs, map_mul] at hπ
    have hπG_zero : π G = 0 := (mul_eq_zero.mp hπ.symm).resolve_left hπ_L_ne
    have hX0_dvd_G : MvPolynomial.X (Sum.inl 0) ∣ G := by
      have hd := dvd_X_sub_killX (Sum.inl (0 : Fin (m + 1))) G
      change MvPolynomial.X (Sum.inl 0) ∣ G - π G at hd
      rwa [hπG_zero, sub_zero] at hd
    obtain ⟨G', hG'⟩ := hX0_dvd_G
    have hG_next : MvPolynomial.X (Sum.inl 0) ^ k * H = L * G' := by
      apply mul_left_cancel₀ (MvPolynomial.X_ne_zero (R := ℂ) (Sum.inl (0 : Fin (m + 1))))
      calc
        MvPolynomial.X (Sum.inl 0) * (MvPolynomial.X (Sum.inl 0) ^ k * H)
          = MvPolynomial.X (Sum.inl 0) ^ (k + 1) * H := by rw [pow_succ']; ring
        _ = L * G := hG
        _ = MvPolynomial.X (Sum.inl 0) * (L * G') := by rw [hG']; ring
    exact dvd_of_X_inl_zero_pow_mul_dvd k ⟨G', hG_next⟩

/-- **Divisibility of the polarized defect polynomial by the sphere kernel**: in any dimension
`n : ℕ`, if `∑ j, ‖P_j(ζ)‖ ^ 2 = ‖Q(ζ)‖ ^ 2` holds at every `ζ ∈ Metric.sphere 0 1` in `ℂⁿ`,
then the polarized sphere kernel `1 - ∑ i : Fin n, X (Sum.inl i) * X (Sum.inr i)` divides
`ballDefectPoly P Q` in `MvPolynomial (Fin n ⊕ Fin n) ℂ`. -/
theorem sphereKernel_dvd_ballDefectPoly {n N : ℕ}
    {P : Fin N → MvPolynomial (Fin n) ℂ} {Q : MvPolynomial (Fin n) ℂ}
    (hsphere : ∀ ζ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      ∑ j, ‖MvPolynomial.eval (fun i ↦ ζ i) (P j)‖ ^ 2 =
        ‖MvPolynomial.eval (fun i ↦ ζ i) Q‖ ^ 2) :
    (1 - ∑ i : Fin n, MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i)) ∣
      ballDefectPoly P Q := by
  classical
  cases n with
  | zero => simp
  | succ m =>
    let X0 : MvPolynomial (Fin (m + 1) ⊕ Fin (m + 1)) ℂ := MvPolynomial.X (Sum.inl 0)
    let Y0 : MvPolynomial (Fin (m + 1) ⊕ Fin (m + 1)) ℂ := MvPolynomial.X (Sum.inr 0)
    let L : MvPolynomial (Fin (m + 1) ⊕ Fin (m + 1)) ℂ :=
      1 - ∑ i : Fin (m + 1), MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i)
    let H : MvPolynomial (Fin (m + 1) ⊕ Fin (m + 1)) ℂ := ballDefectPoly P Q
    let K : ℕ := H.totalDegree
    let ι_rem : Fin (m + 1) ⊕ Fin m → Fin (m + 1) ⊕ Fin (m + 1) :=
      Sum.elim Sum.inl (fun j ↦ Sum.inr j.succ)
    let T₀ : MvPolynomial (Fin (m + 1) ⊕ Fin m) ℂ :=
      1 - ∑ j : Fin m, MvPolynomial.X (Sum.inl j.succ) * MvPolynomial.X (Sum.inr j)
    let R₀ : MvPolynomial (Fin (m + 1) ⊕ Fin m) ℂ :=
      ∑ s ∈ H.support,
        MvPolynomial.C (H.coeff s) *
          MvPolynomial.X (Sum.inl 0) ^ (K - s (Sum.inr 0) + s (Sum.inl 0)) *
          (∏ j : Fin m, MvPolynomial.X (Sum.inl j.succ) ^ s (Sum.inl j.succ)) *
          (∏ j : Fin m, MvPolynomial.X (Sum.inr j) ^ s (Sum.inr j.succ)) *
          T₀ ^ s (Sum.inr 0)
    let R : MvPolynomial (Fin (m + 1) ⊕ Fin (m + 1)) ℂ := MvPolynomial.rename ι_rem R₀
    have hT₀_ren : MvPolynomial.rename ι_rem T₀ =
        1 - ∑ j : Fin m, MvPolynomial.X (Sum.inl j.succ) * MvPolynomial.X (Sum.inr j.succ) := by
      simp [T₀, ι_rem]
    -- Step 1: L divides X0 ^ K * H - R
    have hL_dvd_diff : L ∣ X0 ^ K * H - R := by
      have hH_sum : X0 ^ K * H =
          ∑ s ∈ H.support, X0 ^ K * MvPolynomial.monomial s (H.coeff s) := by
        conv_lhs => rw [H.as_sum, Finset.mul_sum]
      have hR_sum : R = ∑ s ∈ H.support,
          MvPolynomial.C (H.coeff s) * X0 ^ (K - s (Sum.inr 0) + s (Sum.inl 0)) *
            (∏ j : Fin m, MvPolynomial.X (Sum.inl j.succ) ^ s (Sum.inl j.succ)) *
            (∏ j : Fin m, MvPolynomial.X (Sum.inr j.succ) ^ s (Sum.inr j.succ)) *
            (MvPolynomial.rename ι_rem T₀) ^ s (Sum.inr 0) := by
        dsimp only [R, R₀]; rw [map_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_; simp [ι_rem, X0]
      rw [hH_sum, hR_sum, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun s hs ↦ ?_
      have hs0_le : s (Sum.inr 0) ≤ K := by
        have hdeg := MvPolynomial.le_totalDegree hs
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hdeg
        exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (Sum.inr 0))).trans
          hdeg
      let P_inl : MvPolynomial (Fin (m + 1) ⊕ Fin (m + 1)) ℂ :=
        ∏ j : Fin m, MvPolynomial.X (Sum.inl j.succ) ^ s (Sum.inl j.succ)
      let P_inr : MvPolynomial (Fin (m + 1) ⊕ Fin (m + 1)) ℂ :=
        ∏ j : Fin m, MvPolynomial.X (Sum.inr j.succ) ^ s (Sum.inr j.succ)
      have hmon : X0 ^ K * MvPolynomial.monomial s (H.coeff s) =
          MvPolynomial.C (H.coeff s) * X0 ^ (K - s (Sum.inr 0) + s (Sum.inl 0)) *
            P_inl * P_inr * (X0 * Y0) ^ s (Sum.inr 0) := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fintype.prod_sum_type, Fin.prod_univ_succ, Fin.prod_univ_succ]
        have hpow0 : X0 ^ K * X0 ^ s (Sum.inl 0) =
            X0 ^ (K - s (Sum.inr 0) + s (Sum.inl 0)) * X0 ^ s (Sum.inr 0) := by
          rw [← pow_add, ← pow_add, show K - s (Sum.inr 0) + s (Sum.inl 0) + s (Sum.inr 0) =
            K + s (Sum.inl 0) by omega]
        change X0 ^ K * (MvPolynomial.C (H.coeff s) *
          ((X0 ^ s (Sum.inl 0) * P_inl) * (Y0 ^ s (Sum.inr 0) * P_inr))) = _
        rw [mul_pow]
        linear_combination (MvPolynomial.C (H.coeff s) * P_inl * P_inr * Y0 ^ s (Sum.inr 0)) *
          hpow0
      rw [hmon, ← mul_sub]
      obtain ⟨D, hD⟩ := sub_dvd_pow_sub_pow (X0 * Y0) (MvPolynomial.rename ι_rem T₀) (s (Sum.inr 0))
      have hnegL : X0 * Y0 - MvPolynomial.rename ι_rem T₀ = -L := by
        rw [hT₀_ren]; dsimp only [L, X0, Y0]; rw [Fin.sum_univ_succ]; ring
      rw [hnegL] at hD
      refine ⟨-(MvPolynomial.C (H.coeff s) * X0 ^ (K - s (Sum.inr 0) + s (Sum.inl 0)) *
        P_inl * P_inr * D), ?_⟩
      rw [hD]; ring
    -- Step 2: R₀ vanishes identically via sphere evaluations
    have hR₀_eval : ∀ z : Fin m → ℂ, (∑ j : Fin m, ‖z j‖ ^ 2 < 1) →
        ∀ v : ℂ, ‖v‖ = 1 →
        MvPolynomial.eval
          (Sum.elim (Fin.cons ((Real.sqrt (1 - ∑ j : Fin m, ‖z j‖ ^ 2) : ℂ) * v) z)
            (fun j ↦ star (z j))) R₀ = 0 := by
      intro z hz_lt v hv
      let sr : ℝ := Real.sqrt (1 - ∑ j : Fin m, ‖z j‖ ^ 2)
      have hsr_sq : sr ^ 2 = 1 - ∑ j : Fin m, ‖z j‖ ^ 2 := Real.sq_sqrt (by linarith)
      let ζ : EuclideanSpace ℂ (Fin (m + 1)) := WithLp.toLp 2 (Fin.cons ((sr : ℂ) * v) z)
      have hζ_norm0 : ‖ζ 0‖ ^ 2 = 1 - ∑ j : Fin m, ‖z j‖ ^ 2 := by
        change ‖(sr : ℂ) * v‖ ^ 2 = 1 - ∑ j : Fin m, ‖z j‖ ^ 2
        rw [norm_mul, hv, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          hsr_sq]
      have hζ_sphere : ζ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1 := by
        rw [mem_sphere_zero_iff_norm]
        have hsq : ‖ζ‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, hζ_norm0]
          change 1 - ∑ j : Fin m, ‖z j‖ ^ 2 + ∑ j : Fin m, ‖z j‖ ^ 2 = 1; ring
        nlinarith [norm_nonneg ζ]
      let w_full : Fin (m + 1) ⊕ Fin (m + 1) → ℂ :=
        Sum.elim (fun i ↦ ζ i) (fun i ↦ star (ζ i))
      have hconj_mul (c : ℂ) : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
        change c * (starRingEnd ℂ) c = _
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have hevL : MvPolynomial.eval w_full L = 0 := by
        dsimp only [L]; rw [map_sub, map_one, map_sum]
        have hsum_eval : ∑ i : Fin (m + 1),
            MvPolynomial.eval w_full (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i)) =
            ((∑ i : Fin (m + 1), ‖ζ i‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X]; exact hconj_mul (ζ i)
        have hnorm_sq : ∑ i : Fin (m + 1), ‖ζ i‖ ^ 2 = 1 := by
          rw [← EuclideanSpace.norm_sq_eq, mem_sphere_zero_iff_norm.mp hζ_sphere, one_pow]
        rw [hsum_eval, hnorm_sq, Complex.ofReal_one, sub_self]
      have hevH : MvPolynomial.eval w_full H = 0 := by
        change MvPolynomial.eval w_full (ballDefectPoly P Q) = 0
        rw [eval_ballDefectPoly]
        change MvPolynomial.eval (fun i ↦ ζ i) Q *
            MvPolynomial.eval (fun i ↦ star (ζ i)) (conjMvPolynomial Q) -
          ∑ j : Fin N, MvPolynomial.eval (fun i ↦ ζ i) (P j) *
            MvPolynomial.eval (fun i ↦ star (ζ i)) (conjMvPolynomial (P j)) = 0
        simp_rw [eval_conjMvPolynomial, hconj_mul]
        rw [← Complex.ofReal_sum, hsphere ζ hζ_sphere, sub_self]
      obtain ⟨F, hF⟩ := hL_dvd_diff
      have hev_diff := congrArg (MvPolynomial.eval w_full) hF
      rw [map_sub, map_mul, map_mul, hevH, mul_zero, zero_sub, hevL, zero_mul] at hev_diff
      have hevR : MvPolynomial.eval w_full R = 0 := neg_eq_zero.mp hev_diff
      dsimp only [R] at hevR; rw [MvPolynomial.eval_rename] at hevR
      have harg : w_full ∘ ι_rem =
          Sum.elim (Fin.cons ((sr : ℂ) * v) z) (fun j ↦ star (z j)) := by
        ext (i | j) <;> rfl
      rwa [harg] at hevR
    have hR₀_zero : R₀ = 0 := by
      let e_opt : Fin (m + 1) ⊕ Fin m ≃ Option (Fin m ⊕ Fin m) :=
        { toFun := Sum.elim (Fin.cases none (fun j ↦ some (Sum.inl j))) (fun j ↦ some (Sum.inr j))
          invFun := Option.elim' (Sum.inl 0) (Sum.elim (fun j ↦ Sum.inl j.succ) Sum.inr)
          left_inv := by
            rintro (i | j)
            · exact Fin.cases rfl (fun _ ↦ rfl) i
            · rfl
          right_inv := by rintro (_ | (j | j)) <;> rfl }
      let p_opt : (MvPolynomial (Fin m ⊕ Fin m) ℂ)[X] :=
        MvPolynomial.optionEquivLeft ℂ (Fin m ⊕ Fin m) (MvPolynomial.rename e_opt R₀)
      suffices hp_opt : p_opt = 0 by
        have hren : MvPolynomial.rename e_opt R₀ = 0 :=
          (MvPolynomial.optionEquivLeft ℂ (Fin m ⊕ Fin m)).injective (by simpa [p_opt] using hp_opt)
        exact (MvPolynomial.renameEquiv ℂ e_opt).injective (by simpa using hren)
      refine AddMonoidAlgebra.ext (Finsupp.ext fun a ↦ ?_)
      change p_opt.coeff a = 0
      let r₀ : ℝ := 1 / ((m : ℝ) + 1)
      have hr₀ : 0 < r₀ := by positivity
      refine mvPoly_sum_eq_zero_of_polydisc hr₀ fun z hz ↦ ?_
      have hz_sum_lt : ∑ j : Fin m, ‖z j‖ ^ 2 < 1 := by
        have hle : ∑ j : Fin m, ‖z j‖ ^ 2 ≤ ∑ _j : Fin m, r₀ ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ by nlinarith [hz j, norm_nonneg (z j)]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
        have hmr₀ : (m : ℝ) * r₀ < 1 := by
          dsimp only [r₀]; rw [mul_one_div, div_lt_one (by positivity)]; linarith
        have hr₀_le1 : r₀ ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        nlinarith [sq_nonneg r₀]
      let sr : ℝ := Real.sqrt (1 - ∑ j : Fin m, ‖z j‖ ^ 2)
      have hsr_pos : 0 < sr := Real.sqrt_pos.mpr (by linarith)
      let p_z : ℂ[X] := p_opt.map (MvPolynomial.eval (Sum.elim z (fun j ↦ star (z j))))
      have hp_z_zero : p_z = 0 := by
        refine poly_eq_zero_of_infinite
          (S := (fun v : ℂ ↦ (sr : ℂ) * v) '' {v : ℂ | ‖v‖ = 1})
          (infinite_unit_circle.image
            (mul_right_injective₀ (Complex.ofReal_ne_zero.mpr hsr_pos.ne')).injOn) ?_
        rintro _ ⟨v, hv, rfl⟩
        have hcomp :
            (Polynomial.aeval ((sr : ℂ) * v)).comp
              (((Polynomial.mapAlgHom (MvPolynomial.aeval (Sum.elim z (fun j ↦ star (z j))))).comp
                (MvPolynomial.optionEquivLeft ℂ (Fin m ⊕ Fin m)).toAlgHom).comp
                  (MvPolynomial.rename e_opt)) =
              MvPolynomial.aeval
                (Sum.elim (Fin.cons ((sr : ℂ) * v) z) (fun j ↦ star (z j))) := by
          apply MvPolynomial.algHom_ext
          rintro (i | j)
          · refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [e_opt]
          · simp [e_opt]
        have hval := DFunLike.congr_fun hcomp R₀
        exact hval.trans (hR₀_eval z hz_sum_lt v hv)
      have hc : p_z.coeff a = 0 := by simp [hp_z_zero]
      simpa [p_z, Polynomial.coeff_map] using hc
    have hR_zero : R = 0 := by simp [R, hR₀_zero]
    rw [hR_zero, sub_zero] at hL_dvd_diff
    exact dvd_of_X_inl_zero_pow_mul_dvd K hL_dvd_diff

end SpherePolarization

end PaperLib.SeveralComplexVariables
