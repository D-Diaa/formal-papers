/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.EllipticLef.SemiclassicalSymbol

/-!
# Semiclassical Local Differential Expansion and Recursive Parametrix

This file constructs the exact Euclidean semiclassical symbol calculus for globally extended
differential operators `localExtOp` on `CoordinateSpace n` and builds the recursive semiclassical
parametrix of order `N` for `(localExtOp ... ε)^[M]`:

1. Spatial multiplication and sum lemmas for `Symbol.quantizeUniformCLM` under frequency scaling.
2. The strictly local Schwartz operator `localExtOp` blending a smooth differential operator of
   order `2d` inside `{κ₁ = 1}` with `(-Δ)^d` outside `tsupport κ₁`, with support preservation
   and exact agreement with `I + ε^{2d} L` on functions supported in `{κ₁ = 1}`.
3. Single-step and iterated semiclassical expansion symbols `stepSym` and `iterStepSym`, proving
   exact finite expansions for `(localExtOp ... ε)^[M] (Op(b_ε) u)` with open-set locality.
4. Recursive uniform parametrix symbols `parametrixSym` (order `-2dM - k`), exact cancellation at
   orders `1 ≤ m ≤ N`, cutoff parametrix `cutParametrixSym`, interior remainder `remParametrixSym`,
   commutator error `commParametrixSym` (vanishing outside `tsupport κ₀` and on
   `interior {κ₀ = 1}`), and the exact master identity `cutParametrix_expansion`.
-/

open scoped ContDiff InnerProductSpace FourierTransform SchwartzMap LineDeriv
open MeasureTheory Set Filter Topology ContinuousLinearMap

namespace PaperLib

open TauCeti PaperLib.Geometry.IndexTheory

noncomputable section

/-! ### Part 1: Spatial multiplication and sum lemmas for `quantizeUniformCLM` -/

section SpatialQuantize

variable {n : ℕ} {V W U : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup U] [NormedSpace ℂ U]

/-- Quantizing a purely spatial symbol `Symbol.ofSpatial A` acts by pointwise application of `A`.
-/
public theorem quantizeUniformCLM_ofSpatial_apply [CompleteSpace W] [CompleteSpace U]
    (A : CoordinateSpace n → W →L[ℂ] U) (hA : ContDiff ℝ ∞ A)
    (hAu : (Symbol.ofSpatial A hA).IsUniform) (u : 𝓢(CoordinateSpace n, W))
    (x : CoordinateSpace n) :
    Symbol.quantizeUniformCLM (Symbol.ofSpatial A hA) hAu u x = A x (u x) := by
  rw [Symbol.quantizeUniformCLM_apply]
  have hcoeff : (Symbol.ofSpatial A hA).coefficient = fun p ↦ A p.1 :=
    funext fun p ↦ Symbol.coefficient_ofSpatial A hA p
  rw [hcoeff, quantizeSchwartzValue_comp_fst]

/-- Left composition of `Op(b_ε)` with pointwise multiplication by `Symbol.ofSpatial A` equals
`Op(((Symbol.ofSpatial A).comp b)_ε)`. -/
public theorem quantizeUniformCLM_ofSpatial_comp_scaleFreq [CompleteSpace W] [CompleteSpace U]
    {m : ℝ} (A : CoordinateSpace n → W →L[ℂ] U) (hA : ContDiff ℝ ∞ A)
    (hAu : (Symbol.ofSpatial A hA).IsUniform)
    (b : Symbol n V W m) (hb : b.IsUniform) {ε : ℝ} (hε : 0 < ε)
    (u : 𝓢(CoordinateSpace n, V)) :
    Symbol.quantizeUniformCLM (Symbol.ofSpatial A hA) hAu
        (Symbol.quantizeUniformCLM (b.scaleFreq hε) (hb.scaleFreq hε) u) =
      Symbol.quantizeUniformCLM (((Symbol.ofSpatial A hA).comp b).scaleFreq hε)
        ((hAu.comp hb).scaleFreq hε) u := by
  ext x
  rw [quantizeUniformCLM_ofSpatial_apply, Symbol.quantizeUniformCLM_apply,
    Symbol.quantizeUniformCLM_apply, quantizeSchwartzValue_def, quantizeSchwartzValue_def]
  obtain ⟨C, -, hC⟩ := (b.scaleFreq hε).exists_bound_coefficient_slice x
  have hint := integrable_quantizeSchwartzValue_integrand
    ((b.scaleFreq hε).continuous_coefficient_slice x).aestronglyMeasurable hC (𝓕 u)
  rw [← (A x).integral_comp_comm hint]
  refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
  simp only [Circle.smul_def, map_smul, Symbol.coefficient_scaleFreq, Symbol.coefficient_comp,
    Symbol.coefficient_ofSpatial, comp_apply]

/-- Quantizing `ofSpatialScalar φ` acts by pointwise scalar multiplication
`((φ x : ℝ) : ℂ) • u x`. -/
public theorem quantizeUniformCLM_ofSpatialScalar_apply [CompleteSpace V]
    {φ : CoordinateSpace n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφu : (ofSpatialScalar (V := V) φ hφ).IsUniform) (u : 𝓢(CoordinateSpace n, V))
    (x : CoordinateSpace n) :
    Symbol.quantizeUniformCLM (ofSpatialScalar (V := V) φ hφ) hφu u x =
      ((φ x : ℝ) : ℂ) • u x := by
  rw [Symbol.quantizeUniformCLM_apply]
  have hcoeff : (ofSpatialScalar (V := V) φ hφ).coefficient =
      fun p ↦ (fun y ↦ ((φ y : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V) p.1 :=
    funext fun p ↦ coefficient_ofSpatialScalar φ hφ p
  rw [hcoeff, quantizeSchwartzValue_comp_fst (b := fun y ↦
    ((φ y : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V), smul_apply, ContinuousLinearMap.id_apply]

/-- Left composition of `Op(b_ε)` with pointwise scalar multiplication by `ofSpatialScalar φ`
equals `Op(((ofSpatialScalar φ).comp b)_ε)`. -/
public theorem quantizeUniformCLM_ofSpatialScalar_comp_scaleFreq [CompleteSpace W] {m : ℝ}
    {φ : CoordinateSpace n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφu : (ofSpatialScalar (V := W) φ hφ).IsUniform)
    (b : Symbol n V W m) (hb : b.IsUniform) {ε : ℝ} (hε : 0 < ε)
    (u : 𝓢(CoordinateSpace n, V)) :
    Symbol.quantizeUniformCLM (ofSpatialScalar (V := W) φ hφ) hφu
        (Symbol.quantizeUniformCLM (b.scaleFreq hε) (hb.scaleFreq hε) u) =
      Symbol.quantizeUniformCLM (((ofSpatialScalar (V := W) φ hφ).comp b).scaleFreq hε)
        ((hφu.comp hb).scaleFreq hε) u := by
  ext x
  rw [quantizeUniformCLM_ofSpatialScalar_apply, Symbol.quantizeUniformCLM_apply,
    Symbol.quantizeUniformCLM_apply, quantizeSchwartzValue_def, quantizeSchwartzValue_def,
    ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
  simp only [Circle.smul_def, smul_comm ((φ x : ℝ) : ℂ), Symbol.coefficient_scaleFreq,
    Symbol.coefficient_comp, coefficient_ofSpatialScalar, comp_apply, smul_apply,
    ContinuousLinearMap.id_apply]

/-- Additivity of `Symbol.quantizeUniformCLM` under `Symbol.scaleFreq`. -/
public theorem quantizeUniformCLM_scaleFreq_add {m : ℝ} {a b : Symbol n V W m}
    (ha : a.IsUniform) (hb : b.IsUniform) {ε : ℝ} (hε : 0 < ε) (u : 𝓢(CoordinateSpace n, V)) :
    Symbol.quantizeUniformCLM ((a + b).scaleFreq hε) ((ha.add hb).scaleFreq hε) u =
      Symbol.quantizeUniformCLM (a.scaleFreq hε) (ha.scaleFreq hε) u +
        Symbol.quantizeUniformCLM (b.scaleFreq hε) (hb.scaleFreq hε) u := by
  have h := congrArg (fun T : 𝓢(CoordinateSpace n, V) →L[ℂ] 𝓢(CoordinateSpace n, W) ↦ T u)
    (Symbol.quantizeUniformCLM_add (ha.scaleFreq hε) (hb.scaleFreq hε))
  rw [add_apply] at h
  ext x
  have hx := congrArg (fun f : 𝓢(CoordinateSpace n, W) ↦ f x) h
  simp only [add_apply, Symbol.quantizeUniformCLM_apply] at hx ⊢
  rw [Symbol.scaleFreq_add, hx]

/-- Scalar homogeneity of `Symbol.quantizeUniformCLM` under `Symbol.scaleFreq`. -/
public theorem quantizeUniformCLM_scaleFreq_smul {m : ℝ} {a : Symbol n V W m} (ha : a.IsUniform)
    (c : ℂ) {ε : ℝ} (hε : 0 < ε) (u : 𝓢(CoordinateSpace n, V)) :
    Symbol.quantizeUniformCLM ((c • a).scaleFreq hε) ((ha.smul c).scaleFreq hε) u =
      c • Symbol.quantizeUniformCLM (a.scaleFreq hε) (ha.scaleFreq hε) u := by
  ext x
  simp only [smul_apply, Symbol.quantizeUniformCLM_apply, Symbol.scaleFreq_smul,
    Symbol.coefficient_smul, quantizeSchwartzValue_smul_left]

/-- Order-inclusion invariance of `Symbol.quantizeUniformCLM` under `Symbol.scaleFreq`. -/
public theorem quantizeUniformCLM_scaleFreq_inclusion {m m' : ℝ} {a : Symbol n V W m}
    (ha : a.IsUniform) (hm : m ≤ m') {ε : ℝ} (hε : 0 < ε) (u : 𝓢(CoordinateSpace n, V)) :
    Symbol.quantizeUniformCLM ((Symbol.inclusion hm a).scaleFreq hε)
        ((ha.inclusion hm).scaleFreq hε) u =
      Symbol.quantizeUniformCLM (a.scaleFreq hε) (ha.scaleFreq hε) u := by
  ext x
  simp [Symbol.scaleFreq_inclusion]

/-- Finite-sum additivity of `Symbol.quantizeUniformCLM` under `Symbol.scaleFreq`. -/
public theorem quantizeUniformCLM_scaleFreq_sum {ι : Type*} {m : ℝ} (s : Finset ι)
    (a : ι → Symbol n V W m) (ha : ∀ i, (a i).IsUniform) {ε : ℝ} (hε : 0 < ε)
    (u : 𝓢(CoordinateSpace n, V)) :
    Symbol.quantizeUniformCLM ((∑ i ∈ s, a i).scaleFreq hε)
        ((isUniform_sum s a fun i _ ↦ ha i).scaleFreq hε) u =
      ∑ i ∈ s, Symbol.quantizeUniformCLM ((a i).scaleFreq hε) ((ha i).scaleFreq hε) u := by
  classical
  induction s using Finset.induction with
  | empty =>
    ext x
    simp
  | insert k s hk ih =>
    have hsum : ∑ i ∈ insert k s, a i = a k + ∑ i ∈ s, a i := Finset.sum_insert hk
    have h1 := quantizeUniformCLM_scaleFreq_add (ha k) (isUniform_sum s a fun i _ ↦ ha i) hε u
    ext x
    have hx := congrArg (fun f : 𝓢(CoordinateSpace n, W) ↦ f x) h1
    have hih := congrArg (fun f : 𝓢(CoordinateSpace n, W) ↦ f x) ih
    rw [Symbol.quantizeUniformCLM_apply, hsum]
    rw [Symbol.quantizeUniformCLM_apply, add_apply] at hx
    rw [hx, Finset.sum_insert hk, add_apply, hih]

/-- Pointwise evaluation of a finite sum of quantizations equals the quantization of the summed
coefficients. -/
public theorem sum_quantizeUniformCLM_apply {ι : Type*} {m : ι → ℝ} (s : Finset ι)
    (a : ∀ i, Symbol n V W (m i)) (ha : ∀ i, (a i).IsUniform)
    (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    (∑ i ∈ s, Symbol.quantizeUniformCLM (a i) (ha i) u) x =
      ∫ ζ : CoordinateSpace n,
        𝐞 ⟪ζ, x⟫_ℝ • (∑ i ∈ s, (a i).coefficient (x, (2 * Real.pi) • ζ)) (𝓕 u ζ) := by
  rw [sum_apply]
  have hint : ∀ i ∈ s,
      Integrable (fun ζ : CoordinateSpace n ↦
        𝐞 ⟪ζ, x⟫_ℝ • (a i).coefficient (x, (2 * Real.pi) • ζ) (𝓕 u ζ)) := fun i _ ↦ by
    obtain ⟨C, -, hC⟩ := (a i).exists_bound_coefficient_slice x
    exact integrable_quantizeSchwartzValue_integrand
      ((a i).continuous_coefficient_slice x).aestronglyMeasurable hC (𝓕 u)
  simp only [Symbol.quantizeUniformCLM_apply, quantizeSchwartzValue_def]
  rw [← integral_finsetSum s hint]
  refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
  simp only [FunLike.coe_sum, Finset.sum_apply, Finset.smul_sum]

/-- `coordDerivOp` does not enlarge `tsupport`. -/
public theorem tsupport_coordDerivOp_subset (j : Fin n) (u : 𝓢(CoordinateSpace n, V)) :
    tsupport (coordDerivOp j u : CoordinateSpace n → V) ⊆ tsupport (u : CoordinateSpace n → V) := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closure
  have hne : fderiv ℝ (u : CoordinateSpace n → V) x ≠ 0 := fun h0 ↦ hx (by
    rw [coordDerivOp_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv, h0, zero_apply])
  exact tsupport_fderiv_subset ℝ (subset_tsupport _ hne)

/-- `iterCoordDerivOp` does not enlarge `tsupport`. -/
public theorem tsupport_iterCoordDerivOp_subset (l : List (Fin n)) (u : 𝓢(CoordinateSpace n, V)) :
    tsupport (iterCoordDerivOp l u : CoordinateSpace n → V) ⊆
      tsupport (u : CoordinateSpace n → V) := by
  induction l with
  | nil => rw [iterCoordDerivOp_nil, ContinuousLinearMap.id_apply]
  | cons j rest ih =>
    rw [iterCoordDerivOp_cons, comp_apply]
    exact (tsupport_coordDerivOp_subset j _).trans ih

end SpatialQuantize

/-! ### Part 2: The Euclidean local extended operator `localExtOp` -/

section LocalExtOp

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  (a : (Fin n → ℕ) → CoordinateSpace n → W →L[ℂ] W) (ha : ∀ α, ContDiff ℝ ∞ (a α))
  {κ₁ : CoordinateSpace n → ℝ} (hκ₁ : ContDiff ℝ ∞ κ₁)

/-- Order-`0` spatially cut off coefficient symbol `y ↦ κ₁(y) • a α y`. -/
public def cutCoeffSym (α : Fin n → ℕ) : Symbol n W W 0 :=
  Symbol.ofSpatial
    (fun y ↦ ((κ₁ y : ℝ) : ℂ) • a α y)
    ((Complex.ofRealCLM.contDiff.comp hκ₁).smul (ha α))

@[simp]
public theorem coefficient_cutCoeffSym (α : Fin n → ℕ)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (cutCoeffSym a ha hκ₁ α).coefficient p = ((κ₁ p.1 : ℝ) : ℂ) • a α p.1 :=
  Symbol.coefficient_ofSpatial _ _ p

/-- Compact spatial support of `cutCoeffSym` inherited from `κ₁`. -/
public theorem hasCompactSpatialSupport_cutCoeffSym (hκ₁_cs : HasCompactSupport κ₁)
    (α : Fin n → ℕ) :
    (cutCoeffSym a ha hκ₁ α).HasCompactSpatialSupport := by
  dsimp only [cutCoeffSym]
  exact (Symbol.hasCompactSpatialSupport_ofSpatial_iff _).mpr
    (HasCompactSupport.of_support_subset_isCompact hκ₁_cs
      fun y hy ↦ subset_tsupport _ fun h0 ↦ hy (by simp [h0]))

/-- Uniformity of `cutCoeffSym` inherited from compact support of `κ₁`. -/
public theorem isUniform_cutCoeffSym (hκ₁_cs : HasCompactSupport κ₁) (α : Fin n → ℕ) :
    (cutCoeffSym a ha hκ₁ α).IsUniform :=
  (hasCompactSpatialSupport_cutCoeffSym a ha hκ₁ hκ₁_cs α).isUniform

/-- Left composition of `Op(b_ε)` with pointwise multiplication by `cutCoeffSym`. -/
public theorem quantizeUniformCLM_cutCoeffSym_comp_scaleFreq [CompleteSpace W] {V' : Type*}
    [NormedAddCommGroup V'] [NormedSpace ℂ V'] {m : ℝ} (hκ₁_cs : HasCompactSupport κ₁)
    (α : Fin n → ℕ) (b : Symbol n V' W m) (hb : b.IsUniform) {ε : ℝ} (hε : 0 < ε)
    (u : 𝓢(CoordinateSpace n, V')) :
    Symbol.quantizeUniformCLM (cutCoeffSym a ha hκ₁ α)
        (isUniform_cutCoeffSym a ha hκ₁ hκ₁_cs α)
        (Symbol.quantizeUniformCLM (b.scaleFreq hε) (hb.scaleFreq hε) u) =
      Symbol.quantizeUniformCLM (((cutCoeffSym a ha hκ₁ α).comp b).scaleFreq hε)
        (((isUniform_cutCoeffSym a ha hκ₁ hκ₁_cs α).comp hb).scaleFreq hε) u :=
  quantizeUniformCLM_ofSpatial_comp_scaleFreq _ _ (isUniform_cutCoeffSym a ha hκ₁ hκ₁_cs α)
    b hb hε u

/-- Globally elliptic local extension `I + ε^{2d} (κ₁ L + (1 - κ₁) (-Δ)^d)` on `𝓢(ℝⁿ, W)`,
blending the differential operator `L = ∑_{|α| ≤ 2d} a α ∂^α` inside `{κ₁ = 1}` with `(-Δ)^d`
outside `tsupport κ₁`. -/
public def localExtOp (d : ℕ) (hκ₁_cs : HasCompactSupport κ₁) (ε : ℝ) :
    𝓢(CoordinateSpace n, W) →L[ℂ] 𝓢(CoordinateSpace n, W) :=
  ContinuousLinearMap.id ℂ _ +
    ((ε ^ (2 * d) : ℝ) : ℂ) •
      ((∑ k ∈ Finset.range (d + d + 1),
          ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k,
            Symbol.quantizeUniformCLM (cutCoeffSym a ha hκ₁ α)
                (isUniform_cutCoeffSym a ha hκ₁ hκ₁_cs α) ∘L
              iterCoordDerivOp (multiIndexList α)) +
        ((-1 : ℂ) ^ d) •
          ∑ f : Fin d → Fin n,
            Symbol.quantizeUniformCLM
                (ofSpatialScalar (fun y ↦ 1 - κ₁ y) (contDiff_const.sub hκ₁))
                (isUniform_ofSpatialScalar_one_sub hκ₁ hκ₁_cs) ∘L
              iterCoordDerivOp (lapDirs f))

/-- Pointwise evaluation formula for `localExtOp`. -/
public theorem localExtOp_apply_eval [CompleteSpace W] (d : ℕ) (hκ₁_cs : HasCompactSupport κ₁)
    (ε : ℝ) (u : 𝓢(CoordinateSpace n, W)) (y : CoordinateSpace n) :
    localExtOp a ha hκ₁ d hκ₁_cs ε u y =
      u y + ((ε ^ (2 * d) : ℝ) : ℂ) •
        ((∑ k ∈ Finset.range (d + d + 1),
            ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k,
              ((κ₁ y : ℝ) : ℂ) • a α y (iterCoordDerivOp (multiIndexList α) u y)) +
          ((-1 : ℂ) ^ d) •
            ∑ f : Fin d → Fin n,
              ((1 - κ₁ y : ℝ) : ℂ) • iterCoordDerivOp (lapDirs f) u y) := by
  dsimp only [localExtOp]
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, sum_apply, comp_apply]
  refine congrArg (u y + ((ε ^ (2 * d) : ℝ) : ℂ) • ·) (congrArg₂ (· + ·) ?_ ?_)
  · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    exact (quantizeUniformCLM_ofSpatial_apply _ _
      (isUniform_cutCoeffSym a ha hκ₁ hκ₁_cs α) _ y).trans (by simp)
  · congr 1
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    exact quantizeUniformCLM_ofSpatialScalar_apply (contDiff_const.sub hκ₁) _ _ y

/-- `localExtOp` is strictly local: it does not enlarge `tsupport`. -/
public theorem tsupport_localExtOp_subset [CompleteSpace W] (d : ℕ)
    (hκ₁_cs : HasCompactSupport κ₁) (ε : ℝ) (u : 𝓢(CoordinateSpace n, W)) :
    tsupport (localExtOp a ha hκ₁ d hκ₁_cs ε u : CoordinateSpace n → W) ⊆
      tsupport (u : CoordinateSpace n → W) := by
  refine closure_minimal (fun y hy ↦ ?_) isClosed_closure
  by_contra hy_not
  apply hy
  rw [localExtOp_apply_eval]
  have hu0 : u y = 0 := image_eq_zero_of_notMem_tsupport hy_not
  have hder0 : ∀ l : List (Fin n), iterCoordDerivOp l u y = 0 := fun l ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hy_not (tsupport_iterCoordDerivOp_subset l u h)
  simp [hu0, hder0]

/-- Iterates of `localExtOp` do not enlarge `tsupport`. -/
public theorem tsupport_iterate_localExtOp_subset [CompleteSpace W] (d : ℕ)
    (hκ₁_cs : HasCompactSupport κ₁) (ε : ℝ) (M : ℕ) (u : 𝓢(CoordinateSpace n, W)) :
    tsupport (((localExtOp a ha hκ₁ d hκ₁_cs ε)^[M]) u : CoordinateSpace n → W) ⊆
      tsupport (u : CoordinateSpace n → W) := by
  induction M with
  | zero => exact Subset.rfl
  | succ M ih =>
    rw [Function.iterate_succ_apply']
    exact (tsupport_localExtOp_subset a ha hκ₁ d hκ₁_cs ε _).trans ih

/-- On Schwartz functions supported inside `{y | κ₁ y = 1}`, `localExtOp` agrees identically
with `u + ε^{2d} • ∑_{|α| ≤ 2d} a α · ∂^α u`. -/
public theorem localExtOp_eq_of_tsupport_subset [CompleteSpace W] (d : ℕ)
    (hκ₁_cs : HasCompactSupport κ₁) (ε : ℝ) (u : 𝓢(CoordinateSpace n, W))
    (hu : tsupport (u : CoordinateSpace n → W) ⊆ {y | κ₁ y = 1}) (y : CoordinateSpace n) :
    localExtOp a ha hκ₁ d hκ₁_cs ε u y =
      u y + ((ε ^ (2 * d) : ℝ) : ℂ) •
        ∑ k ∈ Finset.range (d + d + 1),
          ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k,
            a α y (∂^{multiIndexDirs α} u y) := by
  rw [localExtOp_apply_eval]
  by_cases hy : y ∈ tsupport (u : CoordinateSpace n → W)
  · have hκy : κ₁ y = 1 := hu hy
    simp only [hκy, Complex.ofReal_one, one_smul, sub_self, Complex.ofReal_zero, zero_smul,
      Finset.sum_const_zero, smul_zero, add_zero]
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    rw [iterCoordDerivOp_multiIndexList]
  · have hu0 : u y = 0 := image_eq_zero_of_notMem_tsupport hy
    have hder0 : ∀ l : List (Fin n), iterCoordDerivOp l u y = 0 := fun l ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hy (tsupport_iterCoordDerivOp_subset l u h)
    have hmul0 : ∀ α : Fin n → ℕ, ∂^{multiIndexDirs α} u y = 0 := fun α ↦ by
      rw [← iterCoordDerivOp_multiIndexList]
      exact hder0 _
    simp [hu0, hder0, hmul0]

end LocalExtOp

/-! ### Part 3: Principal symbols and expansion symbols `stepSym`, `iterStepSym` -/

section StepSym

variable {n : ℕ} {W V' : Type*}
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup V'] [NormedSpace ℂ V'] {m : ℝ}
  (a : (Fin n → ℕ) → CoordinateSpace n → W →L[ℂ] W) (ha : ∀ α, ContDiff ℝ ∞ (a α))
  {κ₁ : CoordinateSpace n → ℝ} (hκ₁ : ContDiff ℝ ∞ κ₁) (d : ℕ)

/-- Homogeneous order-`2d` polynomial principal symbol of a differential operator with smooth
coefficient family `a`. -/
public def topPolySym : Symbol n W W ((2 * d : ℕ) : ℝ) :=
  ∑ α ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin n)) (d + d)).attach,
    Symbol.inclusion
      (by
        have hlen : (multiIndexList α.1).length = d + d := by
          rw [length_multiIndexList, (Finset.mem_piAntidiag.mp α.2).1]
        rw [hlen]
        push_cast
        linarith)
      ((Symbol.ofSpatial (a α.1) (ha α.1)).comp
        (semiDerivSym (multiIndexList α.1) 0 (Symbol.const (ContinuousLinearMap.id ℂ W))))

/-- Explicit polynomial formula for the coefficient of `topPolySym`. -/
@[simp]
public theorem coefficient_topPolySym (p : CoordinateSpace n × CoordinateSpace n) :
    (topPolySym a ha d).coefficient p =
      ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) (d + d),
        ((multiIndexList α).map
          fun j ↦ Complex.I * (⟪p.2, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℂ)).prod •
          a α p.1 := by
  dsimp only [topPolySym]
  simp only [Symbol.coefficient_sum, Finset.sum_apply, Symbol.coefficient_inclusion,
    Symbol.coefficient_comp, Symbol.coefficient_ofSpatial, coefficient_semiDerivSym_zero,
    Symbol.coefficient_const, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id]
  exact Finset.sum_attach (Finset.piAntidiag (Finset.univ : Finset (Fin n)) (d + d))
    (fun α ↦ ((multiIndexList α).map
      fun j ↦ Complex.I * (⟪p.2, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℂ)).prod • a α p.1)

/-- Globally extended principal symbol
`a₀(y, ξ) = I + κ₁(y) p_{2d}(y, ξ) + (1 - κ₁(y)) ‖ξ‖^{2d} I` of order `2d`. -/
public def extPrincipalSym (κ₁ : CoordinateSpace n → ℝ) (hκ₁ : ContDiff ℝ ∞ κ₁) :
    Symbol n W W ((2 * d : ℕ) : ℝ) :=
  Symbol.inclusion (by positivity : (0 : ℝ) ≤ ((2 * d : ℕ) : ℝ))
      (Symbol.const (ContinuousLinearMap.id ℂ W)) +
    Symbol.inclusion (by norm_num : (0 : ℝ) + ((2 * d : ℕ) : ℝ) ≤ ((2 * d : ℕ) : ℝ))
      ((ofSpatialScalar κ₁ hκ₁).comp (topPolySym a ha d)) +
    Symbol.inclusion (by norm_num : (0 : ℝ) + ((2 * d : ℕ) : ℝ) ≤ ((2 * d : ℕ) : ℝ))
      ((ofSpatialScalar (fun y ↦ 1 - κ₁ y) (contDiff_const.sub hκ₁)).comp
        (∑ f : Fin d → Fin n,
          ((-1 : ℂ) ^ d) •
            Symbol.inclusion (by rw [length_lapDirs]; push_cast; linarith)
              (semiDerivSym (lapDirs f) 0 (Symbol.const (ContinuousLinearMap.id ℂ W)))))

/-- Explicit formula for the coefficient of `extPrincipalSym`. -/
@[simp]
public theorem coefficient_extPrincipalSym (p : CoordinateSpace n × CoordinateSpace n) :
    (extPrincipalSym a ha d κ₁ hκ₁).coefficient p =
      ContinuousLinearMap.id ℂ W +
        ((κ₁ p.1 : ℝ) : ℂ) • (topPolySym a ha d).coefficient p +
        (((1 - κ₁ p.1) * ‖p.2‖ ^ (2 * d) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ W := by
  dsimp only [extPrincipalSym]
  simp only [Symbol.coefficient_add, Pi.add_apply, Symbol.coefficient_inclusion,
    Symbol.coefficient_const, Symbol.coefficient_comp, coefficient_ofSpatialScalar,
    Symbol.coefficient_sum, Finset.sum_apply, Symbol.coefficient_smul, Pi.smul_apply,
    coefficient_semiDerivSym_zero, ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp]
  congr 1
  rw [← Finset.smul_sum, ← Finset.sum_smul, smul_smul, smul_smul, mul_assoc, sum_prod_lapDirs,
    ← Complex.ofReal_mul]

private theorem stepSym_order_le {n d t : ℕ} {m : ℝ}
    (k : {x // x ∈ Finset.range (d + d + 1)}) (htk : 2 * d - k.1 ≤ t)
    (α : {x // x ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k.1}) :
    (0 : ℝ) + (m + ((multiIndexList α.1).length : ℝ) - ((t - (2 * d - k.1) : ℕ) : ℝ)) ≤
      m + ((2 * d : ℕ) : ℝ) - (t : ℝ) := by
  have hk : k.1 ≤ 2 * d := by
    have hlt := Finset.mem_range.mp k.2
    omega
  have hlen : (multiIndexList α.1).length = k.1 := by
    rw [length_multiIndexList, (Finset.mem_piAntidiag.mp α.2).1]
  rw [hlen, Nat.cast_sub htk, Nat.cast_sub hk]
  push_cast
  linarith

/-- Single-step semiclassical symbol coefficient `stepSym a ha hκ₁ d t b` of order
`m + 2d - t` in the exact expansion
`localExtOp ... ε (Op(b_ε) u) = ∑_{t=0}^{2d} ε^t • Op((stepSym ... t b)_ε) u`. -/
public def stepSym (t : ℕ) (b : Symbol n V' W m) :
    Symbol n V' W (m + ((2 * d : ℕ) : ℝ) - (t : ℝ)) :=
  (if ht : t = 0 then
    Symbol.inclusion (by subst ht; simp) b
  else 0) +
  (∑ k ∈ (Finset.range (d + d + 1)).attach,
    if htk : 2 * d - k.1 ≤ t then
      ∑ α ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin n)) k.1).attach,
        Symbol.inclusion (stepSym_order_le k htk α)
          ((cutCoeffSym a ha hκ₁ α.1).comp
            (semiDerivSym (multiIndexList α.1) (t - (2 * d - k.1)) b))
    else 0) +
  (((-1 : ℂ) ^ d) •
    ∑ f : Fin d → Fin n,
      Symbol.inclusion (by rw [length_lapDirs]; push_cast; linarith)
        ((ofSpatialScalar (fun y ↦ 1 - κ₁ y) (contDiff_const.sub hκ₁)).comp
          (semiDerivSym (lapDirs f) t b)))

/-- `stepSym` vanishes for all semiclassical orders `t > 2d`. -/
public theorem stepSym_eq_zero_of_lt {t : ℕ} (ht : 2 * d < t) (b : Symbol n V' W m) :
    stepSym a ha hκ₁ d t b = 0 := by
  dsimp only [stepSym]
  have ht0 : t ≠ 0 := by omega
  simp only [ht0, ↓reduceDIte, zero_add]
  have h1 : ∀ k ∈ (Finset.range (d + d + 1)).attach,
      (if htk : 2 * d - k.1 ≤ t then
        ∑ α ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin n)) k.1).attach,
          Symbol.inclusion (stepSym_order_le k htk α)
            ((cutCoeffSym a ha hκ₁ α.1).comp
              (semiDerivSym (multiIndexList α.1) (t - (2 * d - k.1)) b))
      else 0) = 0 := fun k _ ↦ by
    have hle : 2 * d - k.1 ≤ t := by omega
    simp only [hle, ↓reduceDIte]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    have hk : k.1 ≤ 2 * d := by have := Finset.mem_range.mp k.2; omega
    have hlt : (multiIndexList α.1).length < t - (2 * d - k.1) := by
      rw [length_multiIndexList, (Finset.mem_piAntidiag.mp α.2).1]; omega
    rw [semiDerivSym_eq_zero_of_lt _ hlt b, Symbol.comp_zero, map_zero]
  rw [Finset.sum_eq_zero h1, zero_add,
    Finset.sum_eq_zero (s := Finset.univ) fun f _ ↦ by
      rw [semiDerivSym_eq_zero_of_lt _ (by rw [length_lapDirs]; exact ht) b,
        Symbol.comp_zero, map_zero],
    smul_zero]

/-- `stepSym` maps the zero symbol to zero. -/
public theorem stepSym_zero (t : ℕ) :
    stepSym (V' := V') (m := m) a ha hκ₁ d t 0 = 0 := by
  dsimp only [stepSym]
  have h1 : (if ht : t = 0 then Symbol.inclusion (by subst ht; simp)
      (0 : Symbol n V' W m)
      else (0 : Symbol n V' W (m + ((2 * d : ℕ) : ℝ) - (t : ℝ)))) = 0 := by
    split_ifs
    · exact map_zero _
    · rfl
  have h2 : ∀ k ∈ (Finset.range (d + d + 1)).attach,
      (if htk : 2 * d - k.1 ≤ t then
        ∑ α ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin n)) k.1).attach,
          Symbol.inclusion (stepSym_order_le k htk α)
            ((cutCoeffSym a ha hκ₁ α.1).comp
              (semiDerivSym (multiIndexList α.1) (t - (2 * d - k.1))
                (0 : Symbol n V' W m)))
      else (0 : Symbol n V' W (m + ((2 * d : ℕ) : ℝ) - (t : ℝ)))) = 0 := fun k _ ↦ by
    split_ifs
    · exact Finset.sum_eq_zero fun α _ ↦ by rw [semiDerivSym_zero, Symbol.comp_zero, map_zero]
    · rfl
  rw [h1, Finset.sum_eq_zero h2, zero_add, zero_add,
    Finset.sum_eq_zero (s := Finset.univ) fun f _ ↦ by
      rw [semiDerivSym_zero, Symbol.comp_zero, map_zero],
    smul_zero]

/-- Leading semiclassical order (`t = 0`) of `stepSym` composes with `extPrincipalSym`. -/
public theorem coefficient_stepSym_zero (b : Symbol n V' W m)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (stepSym a ha hκ₁ d 0 b).coefficient p =
      ((extPrincipalSym a ha d κ₁ hκ₁).coefficient p).comp (b.coefficient p) := by
  dsimp only [stepSym]
  simp only [↓reduceDIte, Symbol.coefficient_add, Pi.add_apply, Symbol.coefficient_inclusion,
    Symbol.coefficient_sum, Finset.sum_apply, Symbol.coefficient_smul, Pi.smul_apply]
  have hmid :
      (∑ k ∈ (Finset.range (d + d + 1)).attach,
        (if htk : 2 * d - k.1 ≤ 0 then
          ∑ α ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin n)) k.1).attach,
            Symbol.inclusion (stepSym_order_le k htk α)
              ((cutCoeffSym a ha hκ₁ α.1).comp
                (semiDerivSym (multiIndexList α.1) (0 - (2 * d - k.1)) b))
        else (0 : Symbol n V' W (m + ((2 * d : ℕ) : ℝ) - ((0 : ℕ) : ℝ)))).coefficient p) =
      (((κ₁ p.1 : ℝ) : ℂ) • (topPolySym a ha d).coefficient p).comp (b.coefficient p) := by
    let ktop : {x // x ∈ Finset.range (d + d + 1)} :=
      ⟨d + d, Finset.mem_range.mpr (Nat.lt_succ_self _)⟩
    rw [Finset.sum_eq_single ktop]
    · have htk : 2 * d - ktop.1 ≤ 0 := by dsimp only [ktop]; omega
      have hsemi0 : ∀ (l : List (Fin n)) (r : ℕ), r = 0 →
          (semiDerivSym l r b).coefficient p =
            (l.map fun j ↦ Complex.I * (⟪p.2, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℂ)).prod •
              b.coefficient p := by
        rintro l _ rfl; exact coefficient_semiDerivSym_zero l b p
      simp only [htk, ↓reduceDIte, Symbol.coefficient_sum, Finset.sum_apply,
        Symbol.coefficient_inclusion, Symbol.coefficient_comp, coefficient_cutCoeffSym,
        hsemi0 _ _ (Nat.zero_sub _)]
      dsimp only [ktop]
      rw [Finset.sum_attach (s := Finset.piAntidiag Finset.univ (d + d)) (f := fun α ↦
          (((κ₁ p.1 : ℝ) : ℂ) • a α p.1).comp
            (((multiIndexList α).map fun j ↦
              Complex.I * (⟪p.2, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℂ)).prod • b.coefficient p)),
        coefficient_topPolySym]
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
        smul_apply, map_smul, Finset.smul_sum, smul_smul]
      exact Finset.sum_congr rfl fun c _ ↦ by rw [mul_comm]
    · intro k _ hne
      have hlt : k.1 < d + d := by
        have hle : k.1 ≤ d + d := Nat.lt_succ_iff.mp (Finset.mem_range.mp k.2)
        have hne' : k.1 ≠ d + d := fun h ↦ hne (Subtype.ext h)
        omega
      have hnot : ¬ (2 * d - k.1 ≤ 0) := by omega
      simp only [hnot, ↓reduceDIte, Symbol.coefficient_zero, Pi.zero_apply]
    · intro hmem
      exact absurd (Finset.mem_attach _ _) hmem
  have hlap :
      ((-1 : ℂ) ^ d) •
        (∑ f : Fin d → Fin n,
          ((ofSpatialScalar (fun y ↦ 1 - κ₁ y) (contDiff_const.sub hκ₁)).comp
            (semiDerivSym (lapDirs f) 0 b)).coefficient p) =
      ((((1 - κ₁ p.1) * ‖p.2‖ ^ (2 * d) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ _).comp
        (b.coefficient p) := by
    simp only [Symbol.coefficient_comp, coefficient_ofSpatialScalar,
      coefficient_semiDerivSym_zero, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.id_comp, smul_smul]
    rw [← Finset.sum_smul, smul_smul, Finset.mul_sum]
    have hpull :
        ∑ f : Fin d → Fin n,
          (-1 : ℂ) ^ d * (((lapDirs f).map fun j ↦
              Complex.I * (⟪p.2, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℂ)).prod *
            ((1 - κ₁ p.1 : ℝ) : ℂ)) =
        ((1 - κ₁ p.1 : ℝ) : ℂ) * (((-1 : ℂ) ^ d) *
          ∑ f : Fin d → Fin n,
            ((lapDirs f).map fun j ↦
              Complex.I * (⟪p.2, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℂ)).prod) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun f _ ↦ by ring
    rw [hpull, sum_prod_lapDirs, Complex.ofReal_mul]
  rw [hmid, hlap, coefficient_extPrincipalSym, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.add_comp, ContinuousLinearMap.id_comp]

/-- `stepSym` preserves uniform symbol bounds when `κ₁` has compact support. -/
public theorem isUniform_stepSym (hκ₁_cs : HasCompactSupport κ₁)
    {b : Symbol n V' W m} (hb : b.IsUniform) (t : ℕ) :
    (stepSym a ha hκ₁ d t b).IsUniform := by
  dsimp only [stepSym]
  refine (Symbol.IsUniform.add ?_ ?_).add ?_
  · split_ifs
    · exact hb.inclusion _
    · exact Symbol.isUniform_zero
  · refine isUniform_sum _ _ fun k _ ↦ ?_
    split_ifs
    · refine isUniform_sum _ _ fun α _ ↦ ?_
      exact ((isUniform_cutCoeffSym a ha hκ₁ hκ₁_cs α.1).comp
        (isUniform_semiDerivSym hb _ _)).inclusion _
    · exact Symbol.isUniform_zero
  · refine (isUniform_sum _ _ fun f _ ↦ ?_).smul _
    exact ((isUniform_ofSpatialScalar_one_sub hκ₁ hκ₁_cs).comp
      (isUniform_semiDerivSym hb _ _)).inclusion _

/-- `stepSym` preserves compact spatial support. -/
public theorem hasCompactSpatialSupport_stepSym {b : Symbol n V' W m}
    (hb : b.HasCompactSpatialSupport) (t : ℕ) :
    (stepSym a ha hκ₁ d t b).HasCompactSpatialSupport := by
  dsimp only [stepSym]
  refine (Symbol.HasCompactSpatialSupport.add ?_ ?_).add ?_
  · split_ifs
    · exact hb.inclusion _
    · exact Symbol.hasCompactSpatialSupport_zero
  · refine hasCompactSpatialSupport_sum _ _ fun k _ ↦ ?_
    split_ifs
    · refine hasCompactSpatialSupport_sum _ _ fun α _ ↦ ?_
      exact ((hasCompactSpatialSupport_semiDerivSym hb _ _).comp_left _).inclusion _
    · exact Symbol.hasCompactSpatialSupport_zero
  · refine (hasCompactSpatialSupport_sum _ _ fun f _ ↦ ?_).smul _
    exact ((hasCompactSpatialSupport_semiDerivSym hb _ _).comp_left _).inclusion _

/-- Open-set locality of `stepSym`: if `b₁` and `b₂` agree on an open set `U'`, then
`stepSym ... t b₁` and `stepSym ... t b₂` agree on `U'`. -/
public theorem stepSym_congr_on_isOpen {U' : Set (CoordinateSpace n)} (hU' : IsOpen U')
    {b₁ b₂ : Symbol n V' W m}
    (h : ∀ x ∈ U', ∀ ξ, b₁.coefficient (x, ξ) = b₂.coefficient (x, ξ)) (t : ℕ) :
    ∀ x ∈ U', ∀ ξ,
      (stepSym a ha hκ₁ d t b₁).coefficient (x, ξ) =
        (stepSym a ha hκ₁ d t b₂).coefficient (x, ξ) := by
  intro x hx ξ
  dsimp only [stepSym]
  simp only [Symbol.coefficient_add, Pi.add_apply, Symbol.coefficient_sum, Finset.sum_apply,
    Symbol.coefficient_smul, Pi.smul_apply]
  congr 1
  · congr 1
    · split_ifs
      · simp [h x hx ξ]
      · rfl
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs
      · simp only [Symbol.coefficient_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        simp only [Symbol.coefficient_inclusion, Symbol.coefficient_comp,
          semiDerivSym_congr_on_isOpen hU' h _ _ x hx ξ]
      · rfl
  · congr 1
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    simp only [Symbol.coefficient_inclusion, Symbol.coefficient_comp,
      semiDerivSym_congr_on_isOpen hU' h _ _ x hx ξ]

private theorem localExtOp_diff_part [CompleteSpace W]
    (hκ₁_cs : HasCompactSupport κ₁) (b : Symbol n V' W m) (hb : b.IsUniform)
    {ε : ℝ} (hε : 0 < ε) (u : 𝓢(CoordinateSpace n, V')) :
    ((ε ^ (2 * d) : ℝ) : ℂ) •
      (∑ k ∈ Finset.range (d + d + 1),
        ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k,
          Symbol.quantizeUniformCLM (cutCoeffSym a ha hκ₁ α)
              (isUniform_cutCoeffSym a ha hκ₁ hκ₁_cs α)
            (iterCoordDerivOp (multiIndexList α)
              (Symbol.quantizeUniformCLM (b.scaleFreq hε) (hb.scaleFreq hε) u))) =
    ∑ t ∈ Finset.range (2 * d + 1), ((ε : ℂ) ^ t) •
      ∑ k ∈ (Finset.range (d + d + 1)).attach,
        if 2 * d - k.1 ≤ t then
          ∑ α ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin n)) k.1).attach,
            Symbol.quantizeUniformCLM
              (((cutCoeffSym a ha hκ₁ α.1).comp
                (semiDerivSym (multiIndexList α.1) (t - (2 * d - k.1)) b)).scaleFreq hε)
              (((isUniform_cutCoeffSym a ha hκ₁ hκ₁_cs α.1).comp
                (isUniform_semiDerivSym hb _ _)).scaleFreq hε) u
        else 0 := by
  let qD : (Fin n → ℕ) → ℕ → 𝓢(CoordinateSpace n, W) := fun α r ↦
    Symbol.quantizeUniformCLM (((cutCoeffSym a ha hκ₁ α).comp
        (semiDerivSym (multiIndexList α) r b)).scaleFreq hε)
      (((isUniform_cutCoeffSym a ha hκ₁ hκ₁_cs α).comp
        (isUniform_semiDerivSym hb _ _)).scaleFreq hε) u
  rw [← Finset.sum_attach (s := Finset.range (d + d + 1)), Finset.smul_sum]
  have hterm : ∀ k : {x // x ∈ Finset.range (d + d + 1)},
      ((ε ^ (2 * d) : ℝ) : ℂ) •
        (∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k.1,
          Symbol.quantizeUniformCLM (cutCoeffSym a ha hκ₁ α)
              (isUniform_cutCoeffSym a ha hκ₁ hκ₁_cs α)
            (iterCoordDerivOp (multiIndexList α)
              (Symbol.quantizeUniformCLM (b.scaleFreq hε) (hb.scaleFreq hε) u))) =
      ∑ t ∈ Finset.range (2 * d + 1), ((ε : ℂ) ^ t) •
        if 2 * d - k.1 ≤ t then
          ∑ α ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin n)) k.1).attach,
            qD α.1 (t - (2 * d - k.1))
        else 0 := fun k ↦ by
    have hk : k.1 ≤ 2 * d := by have := Finset.mem_range.mp k.2; omega
    rw [← Finset.sum_attach (s := Finset.piAntidiag Finset.univ k.1), Finset.smul_sum]
    have hα : ∀ α : {x // x ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k.1},
        ((ε ^ (2 * d) : ℝ) : ℂ) •
          Symbol.quantizeUniformCLM (cutCoeffSym a ha hκ₁ α.1)
              (isUniform_cutCoeffSym a ha hκ₁ hκ₁_cs α.1)
            (iterCoordDerivOp (multiIndexList α.1)
              (Symbol.quantizeUniformCLM (b.scaleFreq hε) (hb.scaleFreq hε) u)) =
        ∑ t ∈ Finset.range (2 * d + 1), ((ε : ℂ) ^ t) •
          if 2 * d - k.1 ≤ t then qD α.1 (t - (2 * d - k.1)) else 0 := fun α ↦ by
      have hlen : (multiIndexList α.1).length = k.1 := by
        rw [length_multiIndexList, (Finset.mem_piAntidiag.mp α.2).1]
      have hpow : ((ε ^ (2 * d) : ℝ) : ℂ) =
          ((ε : ℂ) ^ (2 * d - k.1)) * ((ε : ℂ) ^ (multiIndexList α.1).length) := by
        rw [hlen, ← pow_add, Nat.sub_add_cancel hk, Complex.ofReal_pow]
      rw [hpow, mul_smul, ← map_smul,
        iterCoordDerivOp_quantizeUniformCLM_scaleFreq b hb (multiIndexList α.1) hε u,
        map_sum, Finset.smul_sum]
      have hrew : ∀ r ∈ Finset.range ((multiIndexList α.1).length + 1),
          ((ε : ℂ) ^ (2 * d - k.1)) •
            Symbol.quantizeUniformCLM (cutCoeffSym a ha hκ₁ α.1)
              (isUniform_cutCoeffSym a ha hκ₁ hκ₁_cs α.1)
              (((ε : ℂ) ^ r) • Symbol.quantizeUniformCLM
                ((semiDerivSym (multiIndexList α.1) r b).scaleFreq hε)
                ((isUniform_semiDerivSym hb _ _).scaleFreq hε) u) =
          ((ε : ℂ) ^ (2 * d - k.1 + r)) • qD α.1 r := fun r _ ↦ by
        rw [map_smul, smul_smul, ← pow_add,
          quantizeUniformCLM_cutCoeffSym_comp_scaleFreq a ha hκ₁ hκ₁_cs α.1 _
            (isUniform_semiDerivSym hb _ _) hε u]
      rw [Finset.sum_congr rfl hrew, show
          (∑ t ∈ Finset.range (2 * d + 1), ((ε : ℂ) ^ t) •
            if 2 * d - k.1 ≤ t then qD α.1 (t - (2 * d - k.1)) else 0) =
          ∑ t ∈ (Finset.range (2 * d + 1)).filter (fun t ↦ 2 * d - k.1 ≤ t),
            ((ε : ℂ) ^ t) • qD α.1 (t - (2 * d - k.1)) from by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> simp]
      refine Finset.sum_nbij' (fun r ↦ (2 * d - k.1) + r) (fun t ↦ t - (2 * d - k.1))
        (fun r hr ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega), Nat.le_add_right _ _⟩)
        (fun t ht ↦ Finset.mem_range.mpr (by
          have h1 := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
          have h2 := (Finset.mem_filter.mp ht).2; omega))
        (fun r _ ↦ Nat.add_sub_cancel_left _ _)
        (fun t ht ↦ Nat.add_sub_cancel' (Finset.mem_filter.mp ht).2)
        (fun r _ ↦ by rw [Nat.add_sub_cancel_left])
    exact (Finset.sum_congr rfl fun α _ ↦ hα α).trans (by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> simp [Finset.smul_sum])
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ ↦ Finset.smul_sum.symm

private theorem localExtOp_lap_part [CompleteSpace W]
    (hκ₁_cs : HasCompactSupport κ₁) (b : Symbol n V' W m) (hb : b.IsUniform)
    {ε : ℝ} (hε : 0 < ε) (u : 𝓢(CoordinateSpace n, V')) :
    ((ε ^ (2 * d) : ℝ) : ℂ) • (((-1 : ℂ) ^ d) •
      ∑ f : Fin d → Fin n,
        Symbol.quantizeUniformCLM (ofSpatialScalar (fun y ↦ 1 - κ₁ y) (contDiff_const.sub hκ₁))
            (isUniform_ofSpatialScalar_one_sub hκ₁ hκ₁_cs)
          (iterCoordDerivOp (lapDirs f)
            (Symbol.quantizeUniformCLM (b.scaleFreq hε) (hb.scaleFreq hε) u))) =
    ∑ t ∈ Finset.range (2 * d + 1), ((ε : ℂ) ^ t) • (((-1 : ℂ) ^ d) •
      ∑ f : Fin d → Fin n,
        Symbol.quantizeUniformCLM
          (((ofSpatialScalar (fun y ↦ 1 - κ₁ y) (contDiff_const.sub hκ₁)).comp
            (semiDerivSym (lapDirs f) t b)).scaleFreq hε)
          (((isUniform_ofSpatialScalar_one_sub hκ₁ hκ₁_cs).comp
            (isUniform_semiDerivSym hb _ _)).scaleFreq hε) u) := by
  rw [smul_comm, Finset.smul_sum]
  have hf_term : ∀ f : Fin d → Fin n,
      ((ε ^ (2 * d) : ℝ) : ℂ) •
        Symbol.quantizeUniformCLM (ofSpatialScalar (fun y ↦ 1 - κ₁ y) (contDiff_const.sub hκ₁))
            (isUniform_ofSpatialScalar_one_sub hκ₁ hκ₁_cs)
          (iterCoordDerivOp (lapDirs f)
            (Symbol.quantizeUniformCLM (b.scaleFreq hε) (hb.scaleFreq hε) u)) =
      ∑ t ∈ Finset.range (2 * d + 1), ((ε : ℂ) ^ t) •
        Symbol.quantizeUniformCLM
          (((ofSpatialScalar (fun y ↦ 1 - κ₁ y) (contDiff_const.sub hκ₁)).comp
            (semiDerivSym (lapDirs f) t b)).scaleFreq hε)
          (((isUniform_ofSpatialScalar_one_sub hκ₁ hκ₁_cs).comp
            (isUniform_semiDerivSym hb _ _)).scaleFreq hε) u := fun f ↦ by
    rw [← map_smul, Complex.ofReal_pow, ← length_lapDirs f,
      iterCoordDerivOp_quantizeUniformCLM_scaleFreq b hb (lapDirs f) hε u, map_sum]
    refine Finset.sum_congr (by rw [length_lapDirs]) fun t _ ↦ ?_
    rw [map_smul, quantizeUniformCLM_ofSpatialScalar_comp_scaleFreq _ _ _
      (isUniform_semiDerivSym hb _ _) hε u]
  rw [Finset.sum_congr rfl fun f _ ↦ hf_term f, Finset.sum_comm, Finset.smul_sum]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [← Finset.smul_sum, smul_comm]

/-- **Exact single-step semiclassical expansion** of `localExtOp ... ε (Op(b_ε) u)`. -/
public theorem localExtOp_quantizeUniformCLM_scaleFreq [CompleteSpace W]
    (hκ₁_cs : HasCompactSupport κ₁) (b : Symbol n V' W m) (hb : b.IsUniform)
    {ε : ℝ} (hε : 0 < ε) (u : 𝓢(CoordinateSpace n, V')) :
    localExtOp a ha hκ₁ d hκ₁_cs ε
        (Symbol.quantizeUniformCLM (b.scaleFreq hε) (hb.scaleFreq hε) u) =
      ∑ t ∈ Finset.range (2 * d + 1),
        ((ε : ℂ) ^ t) •
          Symbol.quantizeUniformCLM ((stepSym a ha hκ₁ d t b).scaleFreq hε)
            ((isUniform_stepSym a ha hκ₁ d hκ₁_cs hb t).scaleFreq hε) u := by
  have h1 : Symbol.quantizeUniformCLM (b.scaleFreq hε) (hb.scaleFreq hε) u =
      ∑ t ∈ Finset.range (2 * d + 1), ((ε : ℂ) ^ t) •
        if t = 0 then Symbol.quantizeUniformCLM (b.scaleFreq hε) (hb.scaleFreq hε) u else 0 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro t _ ht; simp [ht]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
  dsimp only [localExtOp]
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, sum_apply, comp_apply,
    smul_add, ← add_assoc]
  rw [localExtOp_diff_part a ha hκ₁ d hκ₁_cs b hb hε u,
    localExtOp_lap_part hκ₁ d hκ₁_cs b hb hε u, h1,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← smul_add, ← smul_add]
  congr 1
  refine SchwartzMap.ext fun x ↦ ?_
  have hint_sym : ∀ {r : ℝ} (c : Symbol n V' W r),
      Integrable fun ζ : CoordinateSpace n ↦
        𝐞 ⟪ζ, x⟫_ℝ • (c.scaleFreq hε).coefficient (x, (2 * Real.pi) • ζ) (𝓕 u ζ) := fun c ↦ by
    obtain ⟨C, -, hC⟩ := (c.scaleFreq hε).exists_bound_coefficient_slice x
    exact integrable_quantizeSchwartzValue_integrand
      ((c.scaleFreq hε).continuous_coefficient_slice x).aestronglyMeasurable hC (𝓕 u)
  let s1 : Symbol n V' W (m + ((2 * d : ℕ) : ℝ) - (t : ℝ)) :=
    if ht : t = 0 then Symbol.inclusion (by subst ht; simp) b else 0
  let s2 : {x // x ∈ Finset.range (d + d + 1)} →
      Symbol n V' W (m + ((2 * d : ℕ) : ℝ) - (t : ℝ)) := fun k ↦
    if htk : 2 * d - k.1 ≤ t then
      ∑ α ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin n)) k.1).attach,
        Symbol.inclusion (stepSym_order_le k htk α)
          ((cutCoeffSym a ha hκ₁ α.1).comp
            (semiDerivSym (multiIndexList α.1) (t - (2 * d - k.1)) b))
    else 0
  let s3 : Symbol n V' W (m + ((2 * d : ℕ) : ℝ) - (t : ℝ)) :=
    ((-1 : ℂ) ^ d) •
      ∑ f : Fin d → Fin n,
        Symbol.inclusion (by rw [length_lapDirs]; push_cast; linarith)
          ((ofSpatialScalar (fun y ↦ 1 - κ₁ y) (contDiff_const.sub hκ₁)).comp
            (semiDerivSym (lapDirs f) t b))
  have ht1 :
      (if t = 0 then Symbol.quantizeUniformCLM (b.scaleFreq hε) (hb.scaleFreq hε) u else 0) x =
        ∫ ζ : CoordinateSpace n,
          𝐞 ⟪ζ, x⟫_ℝ • (s1.scaleFreq hε).coefficient (x, (2 * Real.pi) • ζ) (𝓕 u ζ) := by
    dsimp only [s1]
    split_ifs with ht
    · rw [Symbol.quantizeUniformCLM_apply, quantizeSchwartzValue_def]
      exact integral_congr_ae (ae_of_all _ fun ζ ↦ by simp)
    · simp
  have ht2 :
      (∑ k ∈ (Finset.range (d + d + 1)).attach,
        if 2 * d - k.1 ≤ t then
          ∑ α ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin n)) k.1).attach,
            Symbol.quantizeUniformCLM
              (((cutCoeffSym a ha hκ₁ α.1).comp
                (semiDerivSym (multiIndexList α.1) (t - (2 * d - k.1)) b)).scaleFreq hε)
              (((isUniform_cutCoeffSym a ha hκ₁ hκ₁_cs α.1).comp
                (isUniform_semiDerivSym hb _ _)).scaleFreq hε) u
        else 0) x =
      ∫ ζ : CoordinateSpace n,
        𝐞 ⟪ζ, x⟫_ℝ • ((∑ k ∈ (Finset.range (d + d + 1)).attach, s2 k).scaleFreq hε).coefficient
          (x, (2 * Real.pi) • ζ) (𝓕 u ζ) := by
    rw [sum_apply]
    trans ∑ k ∈ (Finset.range (d + d + 1)).attach,
        ∫ ζ : CoordinateSpace n,
          𝐞 ⟪ζ, x⟫_ℝ • ((s2 k).scaleFreq hε).coefficient (x, (2 * Real.pi) • ζ) (𝓕 u ζ)
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [s2]
      split_ifs with htk
      · rw [sum_quantizeUniformCLM_apply]
        exact integral_congr_ae (ae_of_all _ fun ζ ↦ by
          simp only [Symbol.coefficient_scaleFreq, Symbol.coefficient_sum, Finset.sum_apply,
            Symbol.coefficient_inclusion])
      · simp
    · rw [← integral_finsetSum _ fun k _ ↦ hint_sym (s2 k)]
      exact integral_congr_ae (ae_of_all _ fun ζ ↦ by
        simp only [Symbol.coefficient_scaleFreq, Symbol.coefficient_sum, Finset.sum_apply,
          FunLike.coe_sum, Finset.smul_sum])
  have ht3 :
      (((-1 : ℂ) ^ d) •
        ∑ f : Fin d → Fin n,
          Symbol.quantizeUniformCLM
            (((ofSpatialScalar (fun y ↦ 1 - κ₁ y) (contDiff_const.sub hκ₁)).comp
              (semiDerivSym (lapDirs f) t b)).scaleFreq hε)
            (((isUniform_ofSpatialScalar_one_sub hκ₁ hκ₁_cs).comp
              (isUniform_semiDerivSym hb _ _)).scaleFreq hε) u) x =
      ∫ ζ : CoordinateSpace n,
        𝐞 ⟪ζ, x⟫_ℝ • (s3.scaleFreq hε).coefficient (x, (2 * Real.pi) • ζ) (𝓕 u ζ) := by
    rw [smul_apply, sum_quantizeUniformCLM_apply, ← integral_smul]
    exact integral_congr_ae (ae_of_all _ fun ζ ↦ by
      dsimp only [s3]
      simp only [Circle.smul_def, Symbol.coefficient_scaleFreq, Symbol.coefficient_smul,
        Pi.smul_apply, Symbol.coefficient_sum, Finset.sum_apply, Symbol.coefficient_inclusion,
        smul_apply, smul_comm ((-1 : ℂ) ^ d)])
  have hint12 : Integrable fun ζ : CoordinateSpace n ↦
      𝐞 ⟪ζ, x⟫_ℝ • (s1.scaleFreq hε).coefficient (x, (2 * Real.pi) • ζ) (𝓕 u ζ) +
      𝐞 ⟪ζ, x⟫_ℝ • ((∑ k ∈ (Finset.range (d + d + 1)).attach, s2 k).scaleFreq hε).coefficient
        (x, (2 * Real.pi) • ζ) (𝓕 u ζ) :=
    (hint_sym s1).add (hint_sym (∑ k ∈ (Finset.range (d + d + 1)).attach, s2 k))
  rw [add_apply, add_apply, ht1, ht2, ht3,
    ← integral_add (hint_sym s1) (hint_sym _),
    ← integral_add hint12 (hint_sym s3),
    Symbol.quantizeUniformCLM_apply, quantizeSchwartzValue_def]
  exact integral_congr_ae (ae_of_all _ fun ζ ↦ by
    change _ = 𝐞 ⟪ζ, x⟫_ℝ • ((s1 + ∑ k ∈ (Finset.range (d + d + 1)).attach, s2 k + s3).scaleFreq
      hε).coefficient (x, (2 * Real.pi) • ζ) (𝓕 u ζ)
    simp only [Symbol.coefficient_scaleFreq, Symbol.coefficient_add, Pi.add_apply,
      add_apply, smul_add])

/-- Iterated semiclassical expansion symbols `iterStepSym a ha hκ₁ d M t b` of order
`m + 2dM - t` for
`(localExtOp ... ε)^[M] (Op(b_ε) u) = ∑_{t=0}^{2dM} ε^t • Op((iterStepSym ... M t b)_ε) u`. -/
public def iterStepSym :
    (M : ℕ) → (t : ℕ) → Symbol n V' W m → Symbol n V' W (m + ((2 * d * M : ℕ) : ℝ) - (t : ℝ))
  | 0, 0, b => Symbol.inclusion (by simp) b
  | 0, _ + 1, _ => 0
  | M + 1, t, b =>
      ∑ s ∈ (Finset.range (t + 1)).attach,
        Symbol.inclusion
          (by
            rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp s.2))]
            push_cast; ring_nf; linarith)
          (stepSym a ha hκ₁ d s.1 (iterStepSym M (t - s.1) b))

/-- `iterStepSym` vanishes for all semiclassical orders `t > 2dM`. -/
public theorem iterStepSym_eq_zero_of_lt (M : ℕ) {t : ℕ} (ht : 2 * d * M < t)
    (b : Symbol n V' W m) : iterStepSym a ha hκ₁ d M t b = 0 := by
  induction M generalizing t with
  | zero => cases t with | zero => omega | succ t => rfl
  | succ M ih =>
    dsimp only [iterStepSym]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hs : 2 * d < s.1
    · rw [stepSym_eq_zero_of_lt a ha hκ₁ d hs, map_zero]
    · have hmul : 2 * d * (M + 1) = 2 * d * M + 2 * d := by ring
      rw [ih (by omega), stepSym_zero, map_zero]

/-- `iterStepSym` maps the zero symbol to zero. -/
public theorem iterStepSym_zero (M t : ℕ) :
    iterStepSym (V' := V') (m := m) a ha hκ₁ d M t 0 = 0 := by
  induction M generalizing t with
  | zero => cases t with | zero => simp [iterStepSym] | succ t => rfl
  | succ M ih =>
    exact Finset.sum_eq_zero fun s _ ↦ by rw [ih (t - s.1), stepSym_zero, map_zero]

/-- Leading semiclassical order (`t = 0`) of `iterStepSym` composes with
`symPow (extPrincipalSym ...) M`. -/
public theorem coefficient_iterStepSym_zero (M : ℕ) (b : Symbol n V' W m)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (iterStepSym a ha hκ₁ d M 0 b).coefficient p =
      ((symPow (extPrincipalSym a ha d κ₁ hκ₁) M).coefficient p).comp (b.coefficient p) := by
  induction M with
  | zero => simp [iterStepSym, ContinuousLinearMap.id_comp]
  | succ M ih =>
    dsimp only [iterStepSym]
    rw [Symbol.coefficient_sum, Finset.sum_apply,
      Finset.sum_eq_single (⟨0, Finset.mem_range.mpr Nat.zero_lt_one⟩ :
        {x // x ∈ Finset.range 1})]
    · rw [Symbol.coefficient_inclusion, Nat.sub_zero, coefficient_stepSym_zero, ih,
        coefficient_symPow_succ, ContinuousLinearMap.comp_assoc]
    · intro s _ hne; exact absurd (Subtype.ext (Nat.lt_one_iff.mp (Finset.mem_range.mp s.2))) hne
    · intro hmem; exact absurd (Finset.mem_attach _ _) hmem

/-- `iterStepSym` preserves uniform symbol bounds when `κ₁` has compact support. -/
public theorem isUniform_iterStepSym (hκ₁_cs : HasCompactSupport κ₁)
    {b : Symbol n V' W m} (hb : b.IsUniform) (M t : ℕ) :
    (iterStepSym a ha hκ₁ d M t b).IsUniform := by
  induction M generalizing t with
  | zero => cases t with | zero => exact hb.inclusion _ | succ t => exact Symbol.isUniform_zero
  | succ M ih =>
    exact isUniform_sum _ _ fun s _ ↦
      (isUniform_stepSym a ha hκ₁ d hκ₁_cs (ih (t - s.1)) s.1).inclusion _

/-- `iterStepSym` preserves compact spatial support. -/
public theorem hasCompactSpatialSupport_iterStepSym {b : Symbol n V' W m}
    (hb : b.HasCompactSpatialSupport) (M t : ℕ) :
    (iterStepSym a ha hκ₁ d M t b).HasCompactSpatialSupport := by
  induction M generalizing t with
  | zero =>
    cases t with
    | zero => exact hb.inclusion _
    | succ t => exact Symbol.hasCompactSpatialSupport_zero
  | succ M ih =>
    exact hasCompactSpatialSupport_sum _ _ fun s _ ↦
      (hasCompactSpatialSupport_stepSym a ha hκ₁ d (ih (t - s.1)) s.1).inclusion _

/-- Open-set locality of `iterStepSym`. -/
public theorem iterStepSym_congr_on_isOpen {U' : Set (CoordinateSpace n)} (hU' : IsOpen U')
    {b₁ b₂ : Symbol n V' W m}
    (h : ∀ x ∈ U', ∀ ξ, b₁.coefficient (x, ξ) = b₂.coefficient (x, ξ)) (M t : ℕ) :
    ∀ x ∈ U', ∀ ξ,
      (iterStepSym a ha hκ₁ d M t b₁).coefficient (x, ξ) =
        (iterStepSym a ha hκ₁ d M t b₂).coefficient (x, ξ) := by
  induction M generalizing t with
  | zero =>
    cases t with
    | zero => intro x hx ξ; simp [iterStepSym, h x hx ξ]
    | succ t => intro x _ ξ; rfl
  | succ M ih =>
    intro x hx ξ
    dsimp only [iterStepSym]
    simp only [Symbol.coefficient_sum, Finset.sum_apply, Symbol.coefficient_inclusion]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    exact stepSym_congr_on_isOpen a ha hκ₁ d hU' (ih (t - s.1)) s.1 x hx ξ

private theorem iterate_clm_sum {E' : Type*} [AddCommGroup E'] [Module ℂ E'] [TopologicalSpace E']
    (T : E' →L[ℂ] E') (M : ℕ) {ι : Type*} (s : Finset ι) (f : ι → E') :
    (T^[M]) (∑ i ∈ s, f i) = ∑ i ∈ s, (T^[M]) (f i) := by
  induction M with
  | zero => rfl
  | succ M ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    simp_rw [Function.iterate_succ_apply']

private theorem iterate_clm_smul {E' : Type*} [AddCommGroup E'] [Module ℂ E'] [TopologicalSpace E']
    (T : E' →L[ℂ] E') (M : ℕ) (c : ℂ) (x : E') :
    (T^[M]) (c • x) = c • (T^[M]) x := by
  induction M with
  | zero => rfl
  | succ M ih => rw [Function.iterate_succ_apply', ih, map_smul, Function.iterate_succ_apply']

/-- **Exact iterated semiclassical expansion** for `(localExtOp ... ε)^[M] (Op(b_ε) u)`. -/
public theorem iterate_localExtOp_quantizeUniformCLM_scaleFreq [CompleteSpace W]
    (hκ₁_cs : HasCompactSupport κ₁) (b : Symbol n V' W m) (hb : b.IsUniform)
    {ε : ℝ} (hε : 0 < ε) (M : ℕ) (u : 𝓢(CoordinateSpace n, V')) :
    ((localExtOp a ha hκ₁ d hκ₁_cs ε)^[M])
        (Symbol.quantizeUniformCLM (b.scaleFreq hε) (hb.scaleFreq hε) u) =
      ∑ t ∈ Finset.range (2 * d * M + 1),
        ((ε : ℂ) ^ t) •
          Symbol.quantizeUniformCLM ((iterStepSym a ha hκ₁ d M t b).scaleFreq hε)
            ((isUniform_iterStepSym a ha hκ₁ d hκ₁_cs hb M t).scaleFreq hε) u := by
  induction M with
  | zero =>
    simp only [Function.iterate_zero_apply, mul_zero, zero_add, Finset.range_one,
      Finset.sum_singleton, pow_zero, one_smul]
    exact (quantizeUniformCLM_scaleFreq_inclusion hb (by simp) hε u).symm
  | succ M ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    let term : ℕ → ℕ → 𝓢(CoordinateSpace n, W) := fun s r ↦
      Symbol.quantizeUniformCLM
        ((stepSym a ha hκ₁ d s (iterStepSym a ha hκ₁ d M r b)).scaleFreq hε)
        ((isUniform_stepSym a ha hκ₁ d hκ₁_cs
          (isUniform_iterStepSym a ha hκ₁ d hκ₁_cs hb M r) s).scaleFreq hε) u
    have hexp :
        ∑ r ∈ Finset.range (2 * d * M + 1),
          localExtOp a ha hκ₁ d hκ₁_cs ε
            (((ε : ℂ) ^ r) •
              Symbol.quantizeUniformCLM ((iterStepSym a ha hκ₁ d M r b).scaleFreq hε)
                ((isUniform_iterStepSym a ha hκ₁ d hκ₁_cs hb M r).scaleFreq hε) u) =
        ∑ r ∈ Finset.range (2 * d * M + 1),
          ∑ s ∈ Finset.range (2 * d + 1), ((ε : ℂ) ^ (r + s)) • term s r := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_smul, localExtOp_quantizeUniformCLM_scaleFreq a ha hκ₁ d hκ₁_cs _
          (isUniform_iterStepSym a ha hκ₁ d hκ₁_cs hb M r) hε u,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [smul_smul, ← pow_add]
    have hterm_s0 : ∀ {s r : ℕ}, 2 * d < s → term s r = 0 := fun hs ↦ by
      ext x
      simp [term, stepSym_eq_zero_of_lt a ha hκ₁ d hs]
    have hterm_r0 : ∀ {s r : ℕ}, 2 * d * M < r → term s r = 0 := fun hr ↦ by
      ext x
      simp [term, iterStepSym_eq_zero_of_lt a ha hκ₁ d M hr, stepSym_zero]
    have hrhs :
        ∑ t ∈ Finset.range (2 * d * (M + 1) + 1),
          ((ε : ℂ) ^ t) •
            Symbol.quantizeUniformCLM ((iterStepSym a ha hκ₁ d (M + 1) t b).scaleFreq hε)
              ((isUniform_iterStepSym a ha hκ₁ d hκ₁_cs hb (M + 1) t).scaleFreq hε) u =
        ∑ t ∈ Finset.range (2 * d * (M + 1) + 1),
          ∑ s ∈ Finset.range (t + 1), ((ε : ℂ) ^ t) • term s (t - s) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← Finset.smul_sum]
      congr 1
      dsimp only [iterStepSym]
      refine (quantizeUniformCLM_scaleFreq_sum (Finset.range (t + 1)).attach _ (fun s ↦
        (isUniform_stepSym a ha hκ₁ d hκ₁_cs
          (isUniform_iterStepSym a ha hκ₁ d hκ₁_cs hb M (t - s.1)) s.1).inclusion _) hε u).trans ?_
      rw [← Finset.sum_attach (s := Finset.range (t + 1))]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      exact quantizeUniformCLM_scaleFreq_inclusion
        (isUniform_stepSym a ha hκ₁ d hκ₁_cs
          (isUniform_iterStepSym a ha hκ₁ d hκ₁_cs hb M (t - s.1)) s.1) _ hε u
    rw [hexp, hrhs, ← Finset.sum_product', Finset.sum_sigma']
    have hfilt :
        ∑ q ∈ (Finset.range (2 * d * (M + 1) + 1)).sigma (fun t ↦ Finset.range (t + 1)),
          ((ε : ℂ) ^ q.1) • term q.2 (q.1 - q.2) =
        ∑ q ∈ ((Finset.range (2 * d * (M + 1) + 1)).sigma (fun t ↦ Finset.range (t + 1))).filter
            (fun q ↦ q.2 ≤ 2 * d ∧ q.1 - q.2 ≤ 2 * d * M),
          ((ε : ℂ) ^ q.1) • term q.2 (q.1 - q.2) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      split_ifs with hq
      · rfl
      · by_cases hs : 2 * d < q.2
        · rw [hterm_s0 hs, smul_zero]
        · rw [hterm_r0 (by omega), smul_zero]
    rw [hfilt]
    refine Finset.sum_nbij' (fun p : ℕ × ℕ ↦ (⟨p.1 + p.2, p.2⟩ : Σ _ : ℕ, ℕ))
      (fun q : Σ _ : ℕ, ℕ ↦ (q.1 - q.2, q.2))
      (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p _ ↦ ?_) (fun q hq ↦ ?_) (fun p _ ↦ ?_)
    · have hr := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hp).1)
      have hs := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hp).2)
      have hmul : 2 * d * (M + 1) = 2 * d * M + 2 * d := by ring
      refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr
          (by dsimp only; omega), Finset.mem_range.mpr (by dsimp only; omega)⟩,
        ⟨hs, by dsimp only; rw [Nat.add_sub_cancel]; exact hr⟩⟩
    · have hcond := (Finset.mem_filter.mp hq).2
      exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    · exact Prod.ext (Nat.add_sub_cancel p.1 p.2) rfl
    · have hts :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hq).1).2)
      exact Sigma.ext (Nat.sub_add_cancel hts) (by simp)
    · simp

end StepSym

/-! ### Part 4: Recursive parametrix symbols, cancellation, and cutoff expansion -/

section ParametrixSym

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  (a : (Fin n → ℕ) → CoordinateSpace n → W →L[ℂ] W) (ha : ∀ α, ContDiff ℝ ∞ (a α))
  {κ₁ : CoordinateSpace n → ℝ} (hκ₁ : ContDiff ℝ ∞ κ₁) (d : ℕ)
  (g₀ : Symbol n W W (-((2 * d : ℕ) : ℝ)))

/-- Recursive global uniform parametrix symbols `q_k` of order `-(2dM + k)` for
`(localExtOp ... ε)^[M]`, defined from a right-inverse principal symbol `g₀` by `q_0 = g₀^M`
and `q_{k+1} = -g₀^M ∘ ∑_{j ≤ k} iterStepSym M (k + 1 - j) q_j`. -/
public def parametrixSym (M : ℕ) :
    (k : ℕ) → Symbol n W W (-(((2 * d * M + k : ℕ) : ℝ)))
  | 0 =>
      Symbol.inclusion (by push_cast; ring_nf; linarith) (symPow g₀ M)
  | k + 1 =>
      -(∑ j : Fin (k + 1),
        Symbol.inclusion
          (by rw [Nat.cast_sub (Nat.le_of_lt j.2)]; push_cast; ring_nf; linarith)
          ((symPow g₀ M).comp
            (iterStepSym a ha hκ₁ d M (k + 1 - j.1) (parametrixSym M j.1))))
termination_by k => k

/-- Every recursive parametrix symbol `parametrixSym` is uniform when `κ₁` has compact support
and `g₀` is uniform. -/
public theorem isUniform_parametrixSym (hκ₁_cs : HasCompactSupport κ₁) (hg₀_u : g₀.IsUniform)
    (M k : ℕ) : (parametrixSym a ha hκ₁ d g₀ M k).IsUniform := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero =>
      rw [parametrixSym]
      exact (isUniform_symPow hg₀_u M).inclusion _
    | succ k =>
      rw [parametrixSym]
      let S : Symbol n W W (-(((2 * d * M + (k + 1) : ℕ) : ℝ))) :=
        ∑ j : Fin (k + 1),
          Symbol.inclusion
            (by rw [Nat.cast_sub (Nat.le_of_lt j.2)]; push_cast; ring_nf; linarith)
            ((symPow g₀ M).comp
              (iterStepSym a ha hκ₁ d M (k + 1 - j.1) (parametrixSym a ha hκ₁ d g₀ M j.1)))
      have hS : S.IsUniform := isUniform_sum Finset.univ _ fun j _ ↦
        ((isUniform_symPow hg₀_u M).comp
          (isUniform_iterStepSym a ha hκ₁ d hκ₁_cs (ih j.1 j.2) M (k + 1 - j.1))).inclusion _
      change (-S).IsUniform
      rw [← neg_one_smul ℂ S]
      exact hS.smul (-1 : ℂ)

/-- Leading (`k = 0`) coefficient of `parametrixSym` equals the `M`-th power of `g₀`. -/
public theorem coefficient_parametrixSym_zero (M : ℕ) (p : CoordinateSpace n × CoordinateSpace n) :
    (parametrixSym a ha hκ₁ d g₀ M 0).coefficient p = (symPow g₀ M).coefficient p := by
  rw [parametrixSym, Symbol.coefficient_inclusion]

/-- At zero frequency `ξ = 0`, if `g₀(y, 0) = id`, the leading parametrix symbol equals `id`. -/
public theorem coefficient_parametrixSym_zero_at_zero
    (hg₀_zero : ∀ y, g₀.coefficient (y, 0) = ContinuousLinearMap.id ℂ W)
    (M : ℕ) (y : CoordinateSpace n) :
    (parametrixSym a ha hκ₁ d g₀ M 0).coefficient (y, 0) = ContinuousLinearMap.id ℂ W := by
  rw [coefficient_parametrixSym_zero]
  exact coefficient_symPow_of_eq_id _ (hg₀_zero y) M

/-- **Exact recursive cancellation**: whenever `extPrincipalSym` is right-inverted pointwise by
`g₀`, for every `k : ℕ`, the order-`k + 1` total symbol in `(localExtOp ε)^[M] (∑ q_j ε^j)`
vanishes identically. -/
public theorem parametrixSym_cancellation
    (hg₀_inv : ∀ p,
      ((extPrincipalSym a ha d κ₁ hκ₁).coefficient p).comp (g₀.coefficient p) =
        ContinuousLinearMap.id ℂ W)
    (M k : ℕ) (p : CoordinateSpace n × CoordinateSpace n) :
    ∑ j ∈ Finset.range (k + 2),
      (iterStepSym a ha hκ₁ d M (k + 1 - j) (parametrixSym a ha hκ₁ d g₀ M j)).coefficient p =
      0 := by
  rw [Finset.sum_range_succ, Nat.sub_self, coefficient_iterStepSym_zero]
  conv_lhs =>
    arg 2
    arg 2
    rw [parametrixSym]
  have hcomp_sum := map_sum
    (ContinuousLinearMap.compL ℂ _ _ _ ((symPow (extPrincipalSym a ha d κ₁ hκ₁) M).coefficient p))
    (fun j : Fin (k + 1) ↦
      ((symPow g₀ M).coefficient p).comp
        ((iterStepSym a ha hκ₁ d M (k + 1 - j.1)
          (parametrixSym a ha hκ₁ d g₀ M j.1)).coefficient p))
    Finset.univ
  simp only [ContinuousLinearMap.compL_apply] at hcomp_sum
  simp only [Symbol.coefficient_neg, Pi.neg_apply, Symbol.coefficient_sum, Finset.sum_apply,
    Symbol.coefficient_inclusion, Symbol.coefficient_comp, ContinuousLinearMap.comp_neg, hcomp_sum,
    ← ContinuousLinearMap.comp_assoc,
    coefficient_symPow_comp_symPow _ _ hg₀_inv M p,
    ContinuousLinearMap.id_comp]
  rw [← Fin.sum_univ_eq_sum_range, add_neg_cancel]

/-- Compactly supported cutoff parametrix symbol `κ₀(y) • q_k(y, ξ)` of order `-(2dM + k)`. -/
public def cutParametrixSym {κ₀ : CoordinateSpace n → ℝ} (hκ₀ : ContDiff ℝ ∞ κ₀) (M k : ℕ) :
    Symbol n W W (-(((2 * d * M + k : ℕ) : ℝ))) :=
  Symbol.inclusion (by norm_num)
    ((ofSpatialScalar κ₀ hκ₀).comp (parametrixSym a ha hκ₁ d g₀ M k))

/-- Coefficient formula for `cutParametrixSym`. -/
@[simp]
public theorem coefficient_cutParametrixSym {κ₀ : CoordinateSpace n → ℝ} (hκ₀ : ContDiff ℝ ∞ κ₀)
    (M k : ℕ) (p : CoordinateSpace n × CoordinateSpace n) :
    (cutParametrixSym a ha hκ₁ d g₀ hκ₀ M k).coefficient p =
      ((κ₀ p.1 : ℝ) : ℂ) • (parametrixSym a ha hκ₁ d g₀ M k).coefficient p := by
  simp only [cutParametrixSym, Symbol.coefficient_inclusion, Symbol.coefficient_comp,
    coefficient_ofSpatialScalar, ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp]

/-- `cutParametrixSym` has compact spatial support whenever `κ₀` does. -/
public theorem hasCompactSpatialSupport_cutParametrixSym {κ₀ : CoordinateSpace n → ℝ}
    (hκ₀ : ContDiff ℝ ∞ κ₀) (hκ₀_cs : HasCompactSupport κ₀) (M k : ℕ) :
    (cutParametrixSym a ha hκ₁ d g₀ hκ₀ M k).HasCompactSpatialSupport :=
  ((hasCompactSpatialSupport_ofSpatialScalar hκ₀ hκ₀_cs).comp_right _).inclusion _

/-- `cutParametrixSym` is uniform whenever `κ₀` has compact support. -/
public theorem isUniform_cutParametrixSym {κ₀ : CoordinateSpace n → ℝ} (hκ₀ : ContDiff ℝ ∞ κ₀)
    (hκ₀_cs : HasCompactSupport κ₀) (M k : ℕ) :
    (cutParametrixSym a ha hκ₁ d g₀ hκ₀ M k).IsUniform :=
  (hasCompactSpatialSupport_cutParametrixSym a ha hκ₁ d g₀ hκ₀ hκ₀_cs M k).isUniform

/-- Interior remainder symbol `κ₀ • iterStepSym M t (parametrixSym M j)` of exact order
`-(j + t) ≤ 0`. -/
public def remParametrixSym {κ₀ : CoordinateSpace n → ℝ} (hκ₀ : ContDiff ℝ ∞ κ₀)
    (M t j : ℕ) : Symbol n W W (-(((j + t : ℕ) : ℝ))) :=
  Symbol.inclusion (by push_cast; linarith)
    ((ofSpatialScalar κ₀ hκ₀).comp
      (iterStepSym a ha hκ₁ d M t (parametrixSym a ha hκ₁ d g₀ M j)))

/-- `remParametrixSym` has compact spatial support whenever `κ₀` does. -/
public theorem hasCompactSpatialSupport_remParametrixSym {κ₀ : CoordinateSpace n → ℝ}
    (hκ₀ : ContDiff ℝ ∞ κ₀) (hκ₀_cs : HasCompactSupport κ₀) (M t j : ℕ) :
    (remParametrixSym a ha hκ₁ d g₀ hκ₀ M t j).HasCompactSpatialSupport :=
  ((hasCompactSpatialSupport_ofSpatialScalar hκ₀ hκ₀_cs).comp_right _).inclusion _

/-- Commutator symbol `[iterStepSym M t, κ₀] (parametrixSym M j)` of exact order `-(j + t) ≤ 0`.
-/
public def commParametrixSym {κ₀ : CoordinateSpace n → ℝ} (hκ₀ : ContDiff ℝ ∞ κ₀)
    (M t j : ℕ) : Symbol n W W (-(((j + t : ℕ) : ℝ))) :=
  Symbol.inclusion (by push_cast; linarith)
    (iterStepSym a ha hκ₁ d M t (cutParametrixSym a ha hκ₁ d g₀ hκ₀ M j)) -
  remParametrixSym a ha hκ₁ d g₀ hκ₀ M t j

/-- `commParametrixSym` has compact spatial support whenever `κ₀` does. -/
public theorem hasCompactSpatialSupport_commParametrixSym {κ₀ : CoordinateSpace n → ℝ}
    (hκ₀ : ContDiff ℝ ∞ κ₀) (hκ₀_cs : HasCompactSupport κ₀) (M t j : ℕ) :
    (commParametrixSym a ha hκ₁ d g₀ hκ₀ M t j).HasCompactSpatialSupport :=
  ((hasCompactSpatialSupport_iterStepSym a ha hκ₁ d
      (hasCompactSpatialSupport_cutParametrixSym a ha hκ₁ d g₀ hκ₀ hκ₀_cs M j) M t).inclusion _).sub
    (hasCompactSpatialSupport_remParametrixSym a ha hκ₁ d g₀ hκ₀ hκ₀_cs M t j)

/-- The commutator symbol vanishes identically outside `tsupport κ₀` AND on `interior {κ₀ = 1}`.
-/
public theorem coefficient_commParametrixSym_eq_zero_of_notMem_shell
    {κ₀ : CoordinateSpace n → ℝ} (hκ₀ : ContDiff ℝ ∞ κ₀) (M t j : ℕ)
    {y : CoordinateSpace n} (hy : y ∉ tsupport κ₀ \ interior {z | κ₀ z = 1})
    (ξ : CoordinateSpace n) :
    (commParametrixSym a ha hκ₁ d g₀ hκ₀ M t j).coefficient (y, ξ) = 0 := by
  dsimp only [commParametrixSym, remParametrixSym]
  rw [Symbol.coefficient_sub, Pi.sub_apply, Symbol.coefficient_inclusion,
    Symbol.coefficient_inclusion, Symbol.coefficient_comp, coefficient_ofSpatialScalar,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp]
  by_cases hy0 : y ∈ tsupport κ₀
  · have hy1 : y ∈ interior {z | κ₀ z = 1} := by
      by_contra hnot
      exact hy ⟨hy0, hnot⟩
    have hagree : ∀ x ∈ interior {z | κ₀ z = 1}, ∀ η,
        (cutParametrixSym a ha hκ₁ d g₀ hκ₀ M j).coefficient (x, η) =
          (parametrixSym a ha hκ₁ d g₀ M j).coefficient (x, η) := by
      intro x hx η
      rw [coefficient_cutParametrixSym, interior_subset hx, Complex.ofReal_one, one_smul]
    rw [iterStepSym_congr_on_isOpen a ha hκ₁ d isOpen_interior hagree M t y hy1 ξ,
      interior_subset hy1, Complex.ofReal_one, one_smul, sub_self]
  · have hzero_on : ∀ x ∈ (tsupport κ₀)ᶜ, ∀ η,
        (cutParametrixSym a ha hκ₁ d g₀ hκ₀ M j).coefficient (x, η) =
          (0 : Symbol n W W (-(((2 * d * M + j : ℕ) : ℝ)))).coefficient (x, η) := by
      intro x hx η
      rw [coefficient_cutParametrixSym, image_eq_zero_of_notMem_tsupport hx,
        Complex.ofReal_zero, zero_smul, Symbol.coefficient_zero, Pi.zero_apply]
    rw [iterStepSym_congr_on_isOpen a ha hκ₁ d (isClosed_tsupport κ₀).isOpen_compl hzero_on M t y
        hy0 ξ, iterStepSym_zero, Symbol.coefficient_zero, Pi.zero_apply,
      image_eq_zero_of_notMem_tsupport hy0, Complex.ofReal_zero, zero_smul, sub_self]

/-- **Master cutoff parametrix expansion on Schwartz space**: applying `(localExtOp ... ε)^[M]`
to the order-`N` cutoff parametrix yields multiplication by `κ₀`, plus high-order interior
remainders (`j + t ≥ N + 1`, order `-(j + t) ≤ 0`) and commutator terms supported on the shell
`tsupport κ₀ \ interior {κ₀ = 1}`. -/
public theorem cutParametrix_expansion [CompleteSpace W]
    (hκ₁_cs : HasCompactSupport κ₁)
    (hg₀_inv : ∀ p,
      ((extPrincipalSym a ha d κ₁ hκ₁).coefficient p).comp (g₀.coefficient p) =
        ContinuousLinearMap.id ℂ W)
    {κ₀ : CoordinateSpace n → ℝ} (hκ₀ : ContDiff ℝ ∞ κ₀) (hκ₀_cs : HasCompactSupport κ₀)
    (M N : ℕ) {ε : ℝ} (hε : 0 < ε) (u : 𝓢(CoordinateSpace n, W)) :
    ((localExtOp a ha hκ₁ d hκ₁_cs ε)^[M])
        (∑ j ∈ Finset.range (N + 1),
          ((ε : ℂ) ^ j) •
            Symbol.quantizeUniformCLM
              ((cutParametrixSym a ha hκ₁ d g₀ hκ₀ M j).scaleFreq hε)
              ((isUniform_cutParametrixSym a ha hκ₁ d g₀ hκ₀ hκ₀_cs M j).scaleFreq hε) u) =
      Symbol.quantizeUniformCLM (ofSpatialScalar κ₀ hκ₀)
          (isUniform_ofSpatialScalar hκ₀ hκ₀_cs) u +
      (∑ j ∈ Finset.range (N + 1),
        ∑ t ∈ Finset.range (2 * d * M + 1),
          if N + 1 ≤ j + t then
            ((ε : ℂ) ^ (j + t)) •
              Symbol.quantizeUniformCLM
                ((remParametrixSym a ha hκ₁ d g₀ hκ₀ M t j).scaleFreq hε)
                (((hasCompactSpatialSupport_remParametrixSym a ha hκ₁ d g₀ hκ₀ hκ₀_cs
                  M t j).isUniform).scaleFreq hε) u
          else 0) +
      (∑ j ∈ Finset.range (N + 1),
        ∑ t ∈ Finset.range (2 * d * M + 1),
          ((ε : ℂ) ^ (j + t)) •
            Symbol.quantizeUniformCLM
              ((commParametrixSym a ha hκ₁ d g₀ hκ₀ M t j).scaleFreq hε)
              (((hasCompactSpatialSupport_commParametrixSym a ha hκ₁ d g₀ hκ₀ hκ₀_cs
                M t j).isUniform).scaleFreq hε) u) := by
  let q_rem : ℕ → ℕ → 𝓢(CoordinateSpace n, W) := fun j t ↦
    Symbol.quantizeUniformCLM
      ((remParametrixSym a ha hκ₁ d g₀ hκ₀ M t j).scaleFreq hε)
      (((hasCompactSpatialSupport_remParametrixSym a ha hκ₁ d g₀ hκ₀ hκ₀_cs
        M t j).isUniform).scaleFreq hε) u
  let q_comm : ℕ → ℕ → 𝓢(CoordinateSpace n, W) := fun j t ↦
    Symbol.quantizeUniformCLM
      ((commParametrixSym a ha hκ₁ d g₀ hκ₀ M t j).scaleFreq hε)
      (((hasCompactSpatialSupport_commParametrixSym a ha hκ₁ d g₀ hκ₀ hκ₀_cs
        M t j).isUniform).scaleFreq hε) u
  have hsplit_all :
      ((localExtOp a ha hκ₁ d hκ₁_cs ε)^[M])
        (∑ j ∈ Finset.range (N + 1),
          ((ε : ℂ) ^ j) •
            Symbol.quantizeUniformCLM
              ((cutParametrixSym a ha hκ₁ d g₀ hκ₀ M j).scaleFreq hε)
              ((isUniform_cutParametrixSym a ha hκ₁ d g₀ hκ₀ hκ₀_cs M j).scaleFreq hε) u) =
      (∑ j ∈ Finset.range (N + 1),
        ∑ t ∈ Finset.range (2 * d * M + 1), ((ε : ℂ) ^ (j + t)) • q_rem j t) +
      (∑ j ∈ Finset.range (N + 1),
        ∑ t ∈ Finset.range (2 * d * M + 1), ((ε : ℂ) ^ (j + t)) • q_comm j t) := by
    rw [iterate_clm_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iterate_clm_smul, iterate_localExtOp_quantizeUniformCLM_scaleFreq a ha hκ₁ d hκ₁_cs _
      (isUniform_cutParametrixSym a ha hκ₁ d g₀ hκ₀ hκ₀_cs M j) hε M u,
      Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [smul_smul, ← pow_add, ← smul_add]
    congr 1
    have hrem_u := (hasCompactSpatialSupport_remParametrixSym a ha hκ₁ d g₀ hκ₀ hκ₀_cs
      M t j).isUniform
    have hcomm_u := (hasCompactSpatialSupport_commParametrixSym a ha hκ₁ d g₀ hκ₀ hκ₀_cs
      M t j).isUniform
    have hadd := quantizeUniformCLM_scaleFreq_add hrem_u hcomm_u hε u
    have hsym : remParametrixSym a ha hκ₁ d g₀ hκ₀ M t j +
        commParametrixSym a ha hκ₁ d g₀ hκ₀ M t j =
        Symbol.inclusion (by push_cast; linarith)
          (iterStepSym a ha hκ₁ d M t (cutParametrixSym a ha hκ₁ d g₀ hκ₀ M j)) := by
      dsimp only [commParametrixSym]; abel
    rw [← hadd]
    refine SchwartzMap.ext fun x ↦ ?_
    simp only [Symbol.quantizeUniformCLM_apply, hsym, Symbol.scaleFreq_inclusion,
      Symbol.coefficient_inclusion]
  rw [hsplit_all]
  congr 1
  have hsplit_rem :
      (∑ j ∈ Finset.range (N + 1),
        ∑ t ∈ Finset.range (2 * d * M + 1), ((ε : ℂ) ^ (j + t)) • q_rem j t) =
      (∑ j ∈ Finset.range (N + 1),
        ∑ t ∈ Finset.range (2 * d * M + 1),
          if j + t ≤ N then ((ε : ℂ) ^ (j + t)) • q_rem j t else 0) +
      (∑ j ∈ Finset.range (N + 1),
        ∑ t ∈ Finset.range (2 * d * M + 1),
          if N + 1 ≤ j + t then ((ε : ℂ) ^ (j + t)) • q_rem j t else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hle : j + t ≤ N
    · simp only [hle, show ¬ (N + 1 ≤ j + t) by omega, ↓reduceIte, add_zero]
    · simp only [hle, show N + 1 ≤ j + t by omega, ↓reduceIte, zero_add]
  rw [hsplit_rem]
  congr 1
  have hq_rem_gt : ∀ {j t : ℕ}, 2 * d * M < t → q_rem j t = 0 := fun ht ↦ by
    ext x; simp [q_rem, remParametrixSym, iterStepSym_eq_zero_of_lt a ha hκ₁ d M ht]
  have hlow_reindex :
      (∑ j ∈ Finset.range (N + 1),
        ∑ t ∈ Finset.range (2 * d * M + 1),
          if j + t ≤ N then ((ε : ℂ) ^ (j + t)) • q_rem j t else 0) =
      ∑ m ∈ Finset.range (N + 1), ((ε : ℂ) ^ m) •
        ∑ j ∈ Finset.range (m + 1), q_rem j (m - j) := by
    simp_rw [Finset.smul_sum]
    rw [← Finset.sum_product', Finset.sum_sigma', ← Finset.sum_filter]
    have hfilt_rhs :
        ∑ q ∈ (Finset.range (N + 1)).sigma (fun m ↦ Finset.range (m + 1)),
          ((ε : ℂ) ^ q.1) • q_rem q.2 (q.1 - q.2) =
        ∑ q ∈ ((Finset.range (N + 1)).sigma (fun m ↦ Finset.range (m + 1))).filter
            (fun q ↦ q.1 - q.2 ≤ 2 * d * M),
          ((ε : ℂ) ^ q.1) • q_rem q.2 (q.1 - q.2) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      split_ifs with ht
      · rfl
      · rw [hq_rem_gt (t := q.1 - q.2) (by omega), smul_zero]
    rw [hfilt_rhs]
    refine Finset.sum_nbij' (fun p : ℕ × ℕ ↦ (⟨p.1 + p.2, p.1⟩ : Σ _ : ℕ, ℕ))
      (fun q : Σ _ : ℕ, ℕ ↦ (q.2, q.1 - q.2))
      (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p _ ↦ ?_) (fun q hq ↦ ?_) (fun p _ ↦ ?_)
    · have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      have hle := (Finset.mem_filter.mp hp).2
      have ht := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem.2)
      exact Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr
          (by dsimp only; omega), Finset.mem_range.mpr (by dsimp only; omega)⟩,
        by dsimp only; rw [Nat.add_sub_cancel_left]; exact ht⟩
    · have hsig := Finset.mem_sigma.mp (Finset.mem_filter.mp hq).1
      have hm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hsig.1)
      have hj := Nat.lt_succ_iff.mp (Finset.mem_range.mp hsig.2)
      have ht := (Finset.mem_filter.mp hq).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩
    · exact Prod.ext rfl (Nat.add_sub_cancel_left p.1 p.2)
    · have hj :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hq).1).2)
      exact Sigma.ext (Nat.add_sub_cancel' hj) (by simp)
    · simp
  rw [hlow_reindex, Finset.sum_eq_single 0]
  · rw [pow_zero, one_smul, Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
    refine SchwartzMap.ext fun x ↦ ?_
    simp only [q_rem, Symbol.quantizeUniformCLM_apply]
    congr 1
    funext ⟨y, ξ⟩
    simp only [remParametrixSym, Symbol.coefficient_scaleFreq, Symbol.coefficient_inclusion,
      Symbol.coefficient_comp, coefficient_ofSpatialScalar, coefficient_iterStepSym_zero,
      coefficient_parametrixSym_zero,
      coefficient_symPow_comp_symPow _ _ hg₀_inv M (y, ε • ξ),
      ContinuousLinearMap.comp_id]
  · intro m _ hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    suffices h0 : ∑ j ∈ Finset.range (k + 2), q_rem j (k + 1 - j) = 0 by rw [h0, smul_zero]
    refine SchwartzMap.ext fun x ↦ ?_
    have hsum := sum_quantizeUniformCLM_apply (Finset.range (k + 2))
      (fun j ↦ (remParametrixSym a ha hκ₁ d g₀ hκ₀ M (k + 1 - j) j).scaleFreq hε)
      (fun j ↦ ((hasCompactSpatialSupport_remParametrixSym a ha hκ₁ d g₀ hκ₀ hκ₀_cs
        M (k + 1 - j) j).isUniform).scaleFreq hε) u x
    rw [show (∑ j ∈ Finset.range (k + 2), q_rem j (k + 1 - j)) x =
        ∫ ζ : CoordinateSpace n,
          𝐞 ⟪ζ, x⟫_ℝ •
            (∑ j ∈ Finset.range (k + 2),
              ((remParametrixSym a ha hκ₁ d g₀ hκ₀
                M (k + 1 - j) j).scaleFreq hε).coefficient (x, (2 * Real.pi) • ζ)) (𝓕 u ζ)
      from hsum]
    have hcoeff0 : ∀ ζ : CoordinateSpace n,
        (∑ j ∈ Finset.range (k + 2),
          ((remParametrixSym a ha hκ₁ d g₀ hκ₀
            M (k + 1 - j) j).scaleFreq hε).coefficient (x, (2 * Real.pi) • ζ)) = 0 := fun ζ ↦ by
      simp only [remParametrixSym, Symbol.coefficient_scaleFreq, Symbol.coefficient_inclusion,
        Symbol.coefficient_comp, coefficient_ofSpatialScalar, ContinuousLinearMap.smul_comp,
        ContinuousLinearMap.id_comp, ← Finset.smul_sum,
        parametrixSym_cancellation a ha hκ₁ d g₀ hg₀_inv M k (x, ε • (2 * Real.pi) • ζ),
        smul_zero]
    simp_rw [hcoeff0]
    simp
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0

end ParametrixSym

end

end PaperLib
