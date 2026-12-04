/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.Compact.Spectrum
public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.Sobolev.W1p.InfiniteDimensional

import TauCeti.Analysis.InnerProductSpace.Variational.Compatibility
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Compact-Operator Spectrum and `a.e.` Coefficient Gårding Regularization

Functional-analytic and elliptic PDE foundations for second-order divergence-form operators
`L u = -∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u` on open sets `Ω ⊆ ℝᵈ`, proved under standard Lean axioms:

1. **Compact-operator spectrum & infinite dimensionality of `H¹₀(Ω)`**:
   * `IsCompactOperator.zero_mem_spectrum_of_not_finiteDimensional`: `0 ∈ σ(K)` for any compact
     operator on an infinite-dimensional normed space over a complete nontrivially normed field.
   * `IsCompactOperator.spectrum_compact_operator`: full Riesz–Schauder spectral structure
     (`0 ∈ σ(K)`, nonzero spectrum equals nonzero eigenvalues, countability, finite exterior sets).
   * `TauCeti.W1p0.not_finiteDimensional`: infinite dimensionality of `W^{1,2}_0(Ω, μ)` on any
     nonempty open set `Ω` in a nontrivial finite-dimensional real inner product space.
2. **`a.e.` coefficient regularization, Gårding's inequality, & zero-drift coercivity**:
   * `EllipticPDE.energyFormH1_congr_ae`: `a.e.` invariance of the Sobolev energy form.
   * `EllipticPDE.memLp_energyIntegrand_of_ae_bounds`,
     `EllipticPDE.memLp_energyIntegrand_of_l2Op_ae`,
     `EllipticPDE.memLp_energyIntegrand_of_entrywise_ae`: `L^∞` membership of the pointwise
     energy integrand from `a.e.` bounds, `L2Operator` norm, or entrywise `L^∞` bounds.
   * `EllipticPDE.exists_uniformlyEllipticOn_surrogate_of_ae`,
     `EllipticPDE.exists_uniformlyEllipticOn_surrogate_of_entrywise_ae`: pointwise-bounded
     uniformly elliptic surrogates agreeing `a.e.` on `Ω`.
   * `EllipticPDE.garding_inequality_ae`, `EllipticPDE.garding_inequality_entrywise_ae`:
     explicit-constant Gårding inequalities under `a.e.` `L^∞` coefficients.
   * `EllipticPDE.memLp_entrywise_of_memLp_elementwise`,
     `EllipticPDE.memLp_entrywise_of_memLp_frobenius`: conversion from elementwise or Frobenius
     matrix `L^∞` regularity to entrywise `L^∞` regularity.
   * `EllipticPDE.isCoercive_energyFormH1L0_of_zero_drift_ae`: coercivity on `H¹₀(Ω)` for
     bounded `Ω ⊆ ℝᵈ` (`d ≥ 1`) with `a.e.` zero drift and `a.e.` nonnegative bounded mass.
3. **Abstract Hilbert-space Gårding–Fredholm spectral and resolvent bounds**:
   * `EllipticPDE.spectrum_of_garding`: countability, lower bound `(-γ₀, ∞)`, and finite sublevel
     sets for the real generalized eigenvalue set of any Gårding form relative to a compact map.
   * `EllipticPDE.resolvent_bound_of_garding`: uniform inverse bound from trivial left kernel.
-/

public section

noncomputable section

open Bornology Filter Matrix MeasureTheory Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace

/-! ### Section 1: Spectrum of a Compact Operator on an Infinite-Dimensional Space -/

section CompactSpectrum

namespace IsCompactOperator

/-- Zero belongs to the spectrum of any compact operator on an infinite-dimensional normed space
over a complete nontrivially normed field. -/
theorem zero_mem_spectrum_of_not_finiteDimensional {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {K : E →L[𝕜] E}
    (hK : IsCompactOperator K) (hinf : ¬ FiniteDimensional 𝕜 E) : (0 : 𝕜) ∈ spectrum 𝕜 K := by
  by_contra hnot; rw [spectrum.mem_iff, not_not, map_zero, zero_sub] at hnot
  obtain ⟨u, hu⟩ := hnot; let L : E →L[𝕜] E := -(u⁻¹ : (E →L[𝕜] E)ˣ)
  have hid : (_root_.id : E → E) = ⇑(L.comp K) := by
    have hLK : L.comp K = 1 := by
      change L * K = 1; rw [(neg_eq_iff_eq_neg.mpr hu).symm]; simp [L]
    ext x; simp [hLK]
  exact hinf (FiniteDimensional.of_isCompactOperator_id (hid ▸ hK.clm_comp L))

/-- **Spectrum of a compact operator on an infinite-dimensional real Banach space.**
For any compact bounded linear operator `K` on an infinite-dimensional real Banach space `E`,
`0 ∈ σ(K)`, `σ(K) \ {0}` consists solely of nonzero eigenvalues of `K`, `σ(K) \ {0}` is countable,
and `{μ ∈ σ(K) | δ ≤ |μ|}` is finite for every `δ > 0`. -/
theorem spectrum_compact_operator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {K : E →L[ℝ] E} (hK : IsCompactOperator K) (hinf : ¬ FiniteDimensional ℝ E) :
    (0 : ℝ) ∈ spectrum ℝ K ∧
      spectrum ℝ K \ {0} = {μ : ℝ | Module.End.HasEigenvalue (K.toLinearMap) μ} \ {0} ∧
      (spectrum ℝ K \ {0}).Countable ∧
      ∀ δ : ℝ, 0 < δ → {μ ∈ spectrum ℝ K | δ ≤ |μ|}.Finite := by
  refine ⟨hK.zero_mem_spectrum_of_not_finiteDimensional hinf, ?_,
    hK.countable_spectrum.mono Set.sdiff_subset, fun δ hδ ↦ ?_⟩
  · ext μ; simp only [Set.mem_sdiff, mem_singleton_iff, mem_ofPred_eq]
    exact and_congr_left fun hμ ↦ (hK.hasEigenvalue_iff_mem_spectrum hμ).symm
  · simpa only [Real.norm_eq_abs] using hK.finite_spectrum_norm_ge hδ

end IsCompactOperator

namespace TauCeti.W1p0

/-- On any nonempty open subset `Ω` of a nontrivial finite-dimensional real inner product space,
`W^{1,2}_0(Ω, μ)` is infinite-dimensional. -/
theorem not_finiteDimensional {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E} (hne : (Omega : Set E).Nonempty) :
    ¬ FiniteDimensional ℝ (W1p0 mu Omega 2) := by
  intro hfin
  let J : W1p0 mu Omega 2 →ₗ[ℝ] Lp ℝ 2 (mu.restrict Omega) :=
    (valueL (mu := mu) (Omega := Omega) (p := 2) :
      W1p0 mu Omega 2 →ₗ[ℝ] Lp ℝ 2 (mu.restrict Omega))
  have _ : FiniteDimensional ℝ (LinearMap.range J) := Module.Finite.range J
  have hclosed : IsClosed (Set.range (J : W1p0 mu Omega 2 → Lp ℝ 2 (mu.restrict Omega))) := by
    simpa only [LinearMap.coe_range, ContinuousLinearMap.coe_coe] using
      (LinearMap.range J).isClosed_of_finiteDimensional
  have hsurj : Function.Surjective J := by
    rw [← Set.range_eq_univ, ← hclosed.closure_eq]; exact denseRange_valueL_two.closure_range
  exact L2.not_finiteDimensional_restrict_of_isOpen (𝕜 := ℝ) mu Omega.isOpen hne
    (Module.Finite.of_surjective J hsurj)

end TauCeti.W1p0

end CompactSpectrum

/-! ### Section 2: `a.e.` Coefficient Regularization Bridge & Gårding's Inequality -/

namespace EllipticPDE

open TauCeti TauCeti.PDE

section CongruenceAndRegularization

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-- The Sobolev energy form `energyFormH1` respects `a.e.` equality of `(a, b, c)` on `Ω`. -/
theorem energyFormH1_congr_ae {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)}
    [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
    {a a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b b' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c c' : EuclideanSpace ℝ ι → ℝ} (ha : a =ᵐ[mu.restrict Omega] a')
    (hb : b =ᵐ[mu.restrict Omega] b') (hc : c =ᵐ[mu.restrict Omega] c')
    (u v : W1p mu Omega 2) : energyFormH1 a b c u v = energyFormH1 a' b' c' u v := by
  rw [energyFormH1_def, energyFormH1_def]
  exact integral_congr_ae (by filter_upwards [ha, hb, hc] with x h1 h2 h3; rw [h1, h2, h3])

private lemma ae_norm_le_toReal_eLpNorm_top {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {ν : Measure α} {f : α → F} (hf : MemLp f ⊤ ν) :
    ∀ᵐ x ∂ν, ‖f x‖ ≤ (eLpNorm f ⊤ ν).toReal := by
  have htop := (eLpNorm_exponent_top hf.aestronglyMeasurable).symm
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := ν)] with x hx
  rwa [htop, ← ENNReal.ofReal_toReal hf.eLpNorm_lt_top.ne, ← ofReal_norm,
    ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hx

private lemma aestronglyMeasurable_matrix_of_entrywise {α ι : Type*} [MeasurableSpace α]
    [Finite ι] {ν : Measure α} {a : α → Matrix ι ι ℝ}
    (ha : ∀ i j, AEStronglyMeasurable (fun x ↦ a x i j) ν) : AEStronglyMeasurable a ν := by
  classical
  let _ := Fintype.ofFinite ι
  have hsum : a = fun x ↦ ∑ i : ι, ∑ j : ι, a x i j • Matrix.single i j (1 : ℝ) := by
    ext x i' j'
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single, Matrix.of_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single_of_mem i' (Finset.mem_univ _)
      (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi]),
      Finset.sum_eq_single_of_mem j' (Finset.mem_univ _) (fun j _ hj ↦ by simp [hj])]
    simp
  rw [hsum]
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
    Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ (ha i j).smul aestronglyMeasurable_const

private lemma aestronglyMeasurable_euclidean_of_entrywise {α ι : Type*} [MeasurableSpace α]
    [Finite ι] {ν : Measure α} {b : α → EuclideanSpace ℝ ι}
    (hb : ∀ i, AEStronglyMeasurable (fun x ↦ b x i) ν) : AEStronglyMeasurable b ν := by
  classical
  let _ := Fintype.ofFinite ι
  have hsum : b = fun x ↦ ∑ i : ι, b x i • EuclideanSpace.single i (1 : ℝ) := by
    ext x k; simp [EuclideanSpace.single, Pi.single_apply]
  rw [hsum]
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hb i).smul aestronglyMeasurable_const

/-- `L^∞` bounds holding `a.e.` on `Ω` imply `MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x))
⊤ (mu.restrict Omega)`. -/
theorem memLp_energyIntegrand_of_ae_bounds {ι : Type*} [Fintype ι]
    {mu : Measure (EuclideanSpace ℝ ι)} {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ} {Lam beta gamma : ℝ} (hLam : 0 ≤ Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (ha_ub : ∀ᵐ x ∂(mu.restrict Omega), ∀ η ξ : EuclideanSpace ℝ ι,
      |η ⬝ᵥ (a x *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖)
    (hb_ub : ∀ᵐ x ∂(mu.restrict Omega), ‖b x‖ ≤ beta)
    (hc_ub : ∀ᵐ x ∂(mu.restrict Omega), |c x| ≤ gamma) :
    MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega) := by
  classical
  refine memLp_top_of_bound (aestronglyMeasurable_energyIntegrand ha hb hc) (Lam + beta + gamma) ?_
  filter_upwards [ha_ub, hb_ub, hc_ub] with x hax hbx hcx
  exact opNorm_energyIntegrand_le_of_bounds hLam hax hbx (by simpa [Real.norm_eq_abs] using hcx)

private lemma exists_uniformlyEllipticOn_surrogate_core {ι : Type*} [Fintype ι] [DecidableEq ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ} {lam Lam₀ beta gamma : ℝ}
    (ha_m : AEStronglyMeasurable a (mu.restrict Omega))
    (hb_m : AEStronglyMeasurable b (mu.restrict Omega))
    (hc_m : AEStronglyMeasurable c (mu.restrict Omega)) (hlam : 0 < lam)
    (ha_ell : ∀ᵐ x ∂(mu.restrict Omega), ∀ ξ : EuclideanSpace ℝ ι,
      lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (ha_ub : ∀ᵐ x ∂(mu.restrict Omega), ∀ η ξ : EuclideanSpace ℝ ι,
      |η ⬝ᵥ (a x *ᵥ ξ)| ≤ Lam₀ * ‖η‖ * ‖ξ‖)
    (hbeta : 0 ≤ beta) (hb_ub : ∀ᵐ x ∂(mu.restrict Omega), ‖b x‖ ≤ beta)
    (hgamma : 0 ≤ gamma) (hc_ub : ∀ᵐ x ∂(mu.restrict Omega), |c x| ≤ gamma) :
    ∃ a' b' c', a' =ᵐ[mu.restrict Omega] a ∧ b' =ᵐ[mu.restrict Omega] b ∧
      c' =ᵐ[mu.restrict Omega] c ∧ AEStronglyMeasurable a' (mu.restrict Omega) ∧
      AEStronglyMeasurable b' (mu.restrict Omega) ∧ AEStronglyMeasurable c' (mu.restrict Omega) ∧
      UniformlyEllipticOn (univ : Set (EuclideanSpace ℝ ι)) a' lam (max lam Lam₀) ∧
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a' lam (max lam Lam₀) ∧
      (∀ x, ‖b' x‖ ≤ beta) ∧ (∀ x, |c' x| ≤ gamma) ∧ ∀ u : W1p mu Omega 2,
        lam / 2 * ‖u‖ ^ 2 - (lam / 2 + gamma + beta ^ 2 / (2 * lam)) * ‖W1p.value u‖ ^ 2 ≤
          energyFormH1 a b c u u := by
  classical
  let a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ := fun x ↦
    if (∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ) ∧
        (∀ η ξ : EuclideanSpace ℝ ι, |η ⬝ᵥ (a x *ᵥ ξ)| ≤ Lam₀ * ‖η‖ * ‖ξ‖)
    then a x else lam • (1 : Matrix ι ι ℝ)
  let b' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun x ↦ if ‖b x‖ ≤ beta then b x else 0
  let c' : EuclideanSpace ℝ ι → ℝ := fun x ↦ if |c x| ≤ gamma then c x else 0
  have ha_ae : a' =ᵐ[mu.restrict Omega] a := by
    filter_upwards [ha_ell, ha_ub] with x h1 h2; simp [a', h1, h2]
  have hb_ae : b' =ᵐ[mu.restrict Omega] b := by filter_upwards [hb_ub] with x h; simp [b', h]
  have hc_ae : c' =ᵐ[mu.restrict Omega] c := by filter_upwards [hc_ub] with x h; simp [c', h]
  have ha'_m := ha_m.congr ha_ae.symm
  have hb'_m := hb_m.congr hb_ae.symm
  have hc'_m := hc_m.congr hc_ae.symm
  have ha'_ell : UniformlyEllipticOn (univ : Set (EuclideanSpace ℝ ι)) a' lam (max lam Lam₀) := by
    refine UniformlyEllipticOn.of_bounds hlam (le_max_left lam Lam₀)
      (fun {x} _ ξ ↦ ?_) (fun {x} _ η ξ ↦ ?_)
    · dsimp only [a']; split_ifs with hP
      · exact hP.1 ξ
      · rw [toQuadraticForm'_smul_one]
    · dsimp only [a']; split_ifs with hP
      · exact (hP.2 η ξ).trans (by gcongr; exact le_max_right lam Lam₀)
      · exact abs_dotProduct_smul_one_mulVec_le_of_abs_le
          ((abs_of_pos hlam).trans_le (le_max_left lam Lam₀)) η ξ
  have ha'_ellΩ : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a' lam (max lam Lam₀) :=
    ha'_ell.mono_set (subset_univ _)
  have hb'_pt : ∀ x, ‖b' x‖ ≤ beta := fun x ↦ by
    dsimp only [b']; split_ifs with hx
    · exact hx
    · simpa only [norm_zero] using hbeta
  have hc'_pt : ∀ x, |c' x| ≤ gamma := fun x ↦ by
    dsimp only [c']; split_ifs with hx
    · exact hx
    · simpa only [abs_zero] using hgamma
  refine ⟨a', b', c', ha_ae, hb_ae, hc_ae, ha'_m, hb'_m, hc'_m, ha'_ell, ha'_ellΩ,
    hb'_pt, hc'_pt, fun u ↦ ?_⟩
  rw [energyFormH1_congr_ae ha_ae.symm hb_ae.symm hc_ae.symm u u]
  exact ha'_ellΩ.garding_energyFormH1_self_norm_of_norm_le ha'_m hb'_m hc'_m
    (fun x _ ↦ hb'_pt x) (fun x _ ↦ by simpa only [Real.norm_eq_abs] using hc'_pt x) u

section L2OperatorSurrogate

open scoped Matrix.Norms.L2Operator

private lemma l2Op_ae_ub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ν : Measure (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (ha : MemLp a ⊤ ν) : ∀ᵐ x ∂ν, ∀ η ξ : EuclideanSpace ℝ ι,
      |η ⬝ᵥ (a x *ᵥ ξ)| ≤ (eLpNorm a ⊤ ν).toReal * ‖η‖ * ‖ξ‖ := by
  filter_upwards [ae_norm_le_toReal_eLpNorm_top ha] with x hax η ξ
  rw [← Matrix.inner_toEuclideanCLM]
  calc |⟪η, (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (a x)) ξ⟫_ℝ|
      ≤ ‖η‖ * ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (a x)) ξ‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖η‖ * (‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (a x)‖ * ‖ξ‖) :=
        mul_le_mul_of_nonneg_left ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (a x)).le_opNorm ξ)
          (norm_nonneg _)
    _ = ‖a x‖ * ‖η‖ * ‖ξ‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]; ring
    _ ≤ (eLpNorm a ⊤ ν).toReal * ‖η‖ * ‖ξ‖ := by gcongr

/-- Essential boundedness of `(a, b, c)` in the `L2Operator`, Euclidean, and real norms implies
`L^∞` membership of the pointwise energy integrand `x ↦ energyIntegrand (a x) (b x) (c x)`. -/
theorem memLp_energyIntegrand_of_l2Op_ae {ι : Type*} [Fintype ι] [DecidableEq ι]
    {mu : Measure (EuclideanSpace ℝ ι)} {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ} (ha : MemLp a ⊤ (mu.restrict Omega))
    (hb : MemLp b ⊤ (mu.restrict Omega)) (hc : MemLp c ⊤ (mu.restrict Omega)) :
    MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega) :=
  memLp_energyIntegrand_of_ae_bounds ENNReal.toReal_nonneg ha.aestronglyMeasurable
    hb.aestronglyMeasurable hc.aestronglyMeasurable (l2Op_ae_ub ha)
    (ae_norm_le_toReal_eLpNorm_top hb)
    ((ae_norm_le_toReal_eLpNorm_top hc).mono fun _ hx ↦ by simpa [Real.norm_eq_abs] using hx)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {c : EuclideanSpace ℝ ι → ℝ} {lam : ℝ}
  (ha : MemLp a ⊤ (mu.restrict Omega)) (hb : MemLp b ⊤ (mu.restrict Omega))
  (hc : MemLp c ⊤ (mu.restrict Omega))

include ha hb hc

/-- **Coefficient regularization bridge (`L2Operator` norm).**
Given `a.e.` uniformly elliptic `L^∞` coefficients `(a, b, c)` on `Ω`, constructs pointwise-bounded
everywhere-uniformly-elliptic surrogates `(a', b', c')` agreeing `a.e.` with `(a, b, c)` on `Ω`. -/
theorem exists_uniformlyEllipticOn_surrogate_of_ae (hlam : 0 < lam)
    (ha_ell : ∀ᵐ x ∂(mu.restrict Omega), ∀ ξ : EuclideanSpace ℝ ι,
      lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ) :
    ∃ a' b' c', a' =ᵐ[mu.restrict Omega] a ∧ b' =ᵐ[mu.restrict Omega] b ∧
      c' =ᵐ[mu.restrict Omega] c ∧ AEStronglyMeasurable a' (mu.restrict Omega) ∧
      AEStronglyMeasurable b' (mu.restrict Omega) ∧ AEStronglyMeasurable c' (mu.restrict Omega) ∧
      UniformlyEllipticOn (univ : Set (EuclideanSpace ℝ ι)) a' lam
        (max lam (eLpNorm a ⊤ (mu.restrict Omega)).toReal) ∧
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a' lam
        (max lam (eLpNorm a ⊤ (mu.restrict Omega)).toReal) ∧
      (∀ x, ‖b' x‖ ≤ (eLpNorm b ⊤ (mu.restrict Omega)).toReal) ∧
      (∀ x, |c' x| ≤ (eLpNorm c ⊤ (mu.restrict Omega)).toReal) := by
  obtain ⟨a', b', c', ha', hb', hc', ham, hbm, hcm, hellU, hellΩ, hbpt, hcpt, -⟩ :=
    exists_uniformlyEllipticOn_surrogate_core ha.aestronglyMeasurable hb.aestronglyMeasurable
      hc.aestronglyMeasurable hlam ha_ell (l2Op_ae_ub ha)
      ENNReal.toReal_nonneg (ae_norm_le_toReal_eLpNorm_top hb) ENNReal.toReal_nonneg
      ((ae_norm_le_toReal_eLpNorm_top hc).mono fun _ hx ↦ by simpa [Real.norm_eq_abs] using hx)
  exact ⟨a', b', c', ha', hb', hc', ham, hbm, hcm, hellU, hellΩ, hbpt, hcpt⟩

/-- **Gårding's inequality (`a.e.` `L^∞` coefficients, `L2Operator` norm).**
For `u ∈ W^{1,2}_0(Ω, μ)`, `(λ/2) ‖u‖² ≤ B[u, u] + (λ/2 + ‖c‖_∞ + ‖b‖_∞² / (2λ)) ‖u‖_{L²}²`. -/
theorem garding_inequality_ae (hlam : 0 < lam)
    (ha_ell : ∀ᵐ x ∂(mu.restrict Omega), ∀ ξ : EuclideanSpace ℝ ι,
      lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ) (u : W1p0 mu Omega 2) :
    lam / 2 * ‖u‖ ^ 2 ≤ energyFormH1 a b c (u : W1p mu Omega 2) (u : W1p mu Omega 2) +
      (lam / 2 + (eLpNorm c ⊤ (mu.restrict Omega)).toReal +
        (eLpNorm b ⊤ (mu.restrict Omega)).toReal ^ 2 / (2 * lam)) *
        ‖W1p.value (u : W1p mu Omega 2)‖ ^ 2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hgard⟩ :=
    exists_uniformlyEllipticOn_surrogate_core ha.aestronglyMeasurable hb.aestronglyMeasurable
      hc.aestronglyMeasurable hlam ha_ell (l2Op_ae_ub ha)
      ENNReal.toReal_nonneg (ae_norm_le_toReal_eLpNorm_top hb) ENNReal.toReal_nonneg
      ((ae_norm_le_toReal_eLpNorm_top hc).mono fun _ hx ↦ by simpa [Real.norm_eq_abs] using hx)
  have hu := hgard (u : W1p mu Omega 2); rw [Submodule.norm_coe] at hu; linarith

end L2OperatorSurrogate

private lemma entrywise_ae_ub {ι : Type*} [Fintype ι] {ν : Measure (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (ha : ∀ i j, MemLp (fun x ↦ a x i j) ⊤ ν) :
    ∀ᵐ x ∂ν, ∀ η ξ : EuclideanSpace ℝ ι,
      |η ⬝ᵥ (a x *ᵥ ξ)| ≤ (∑ i, ∑ j, (eLpNorm (fun x ↦ a x i j) ⊤ ν).toReal) * ‖η‖ * ‖ξ‖ := by
  have ha_all := ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
    (ae_norm_le_toReal_eLpNorm_top (ha i j)).mono fun _ hx ↦ by
      simpa only [Real.norm_eq_abs] using hx
  filter_upwards [ha_all] with x hax η ξ
  have h1 := norm_matrixBilinearForm_le_sum_abs (a x)
  have h2 : (∑ i, ∑ j, |a x i j|) ≤ ∑ i, ∑ j, (eLpNorm (fun x ↦ a x i j) ⊤ ν).toReal :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hax i j
  have h3 := (matrixBilinearForm (a x)).le_opNorm₂ η ξ
  rw [matrixBilinearForm_apply, Real.norm_eq_abs] at h3
  exact h3.trans (by gcongr; exact h1.trans h2)

private lemma entrywise_b_ae_ub {ι : Type*} [Fintype ι] {ν : Measure (EuclideanSpace ℝ ι)}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hb : ∀ i, MemLp (fun x ↦ b x i) ⊤ ν) :
    let M : ℝ := ⨆ i, (eLpNorm (fun x ↦ b x i) ⊤ ν).toReal
    0 ≤ M ∧ ∀ᵐ x ∂ν, ‖b x‖ ≤ √(Fintype.card ι : ℝ) * M := by
  intro M
  have hM : 0 ≤ M := by
    by_cases hne : Nonempty ι
    · obtain ⟨i₀⟩ := hne
      exact ENNReal.toReal_nonneg.trans
        (le_ciSup (f := fun i ↦ (eLpNorm (fun x ↦ b x i) ⊤ ν).toReal)
          (Set.finite_range _).bddAbove i₀)
    · rw [not_nonempty_iff] at hne; simp [M]
  refine ⟨hM, ?_⟩
  have hb_all := ae_all_iff.2 fun i ↦ (ae_norm_le_toReal_eLpNorm_top (hb i)).mono fun _ hx ↦ by
    simpa only [Real.norm_eq_abs] using hx
  filter_upwards [hb_all] with x hbx
  have hsq : ‖b x‖ ^ 2 ≤ (√(Fintype.card ι : ℝ) * M) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ i : ι, ‖b x i‖ ^ 2
        ≤ ∑ _i : ι, M ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have hi : |b x i| ≤ M := (hbx i).trans
            (le_ciSup (f := fun j ↦ (eLpNorm (fun x ↦ b x j) ⊤ ν).toReal)
              (Set.finite_range _).bddAbove i)
          rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hi 2
      _ = (Fintype.card ι : ℝ) * M ^ 2 := by simp [nsmul_eq_mul]
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) hM)).2

/-- Entrywise `L^∞` membership of `a`, `b`, and `c` implies `L^∞` membership of the pointwise
energy integrand `x ↦ energyIntegrand (a x) (b x) (c x)` on `Ω`. -/
theorem memLp_energyIntegrand_of_entrywise_ae {ι : Type*} [Fintype ι]
    {mu : Measure (EuclideanSpace ℝ ι)} {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ} (ha : ∀ i j, MemLp (fun x ↦ a x i j) ⊤ (mu.restrict Omega))
    (hb : ∀ i, MemLp (fun x ↦ b x i) ⊤ (mu.restrict Omega)) (hc : MemLp c ⊤ (mu.restrict Omega)) :
    MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega) :=
  memLp_energyIntegrand_of_ae_bounds
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
    (aestronglyMeasurable_matrix_of_entrywise fun i j ↦ (ha i j).aestronglyMeasurable)
    (aestronglyMeasurable_euclidean_of_entrywise fun i ↦ (hb i).aestronglyMeasurable)
    hc.aestronglyMeasurable (entrywise_ae_ub ha) (entrywise_b_ae_ub hb).2
    ((ae_norm_le_toReal_eLpNorm_top hc).mono fun _ hx ↦ by simpa [Real.norm_eq_abs] using hx)

/-- **Coefficient regularization bridge (entrywise `L^∞`).**
Given entrywise `L^∞` coefficients `(a, b, c)` with `a.e.` uniform ellipticity on `Ω`, constructs
pointwise-bounded everywhere-uniformly-elliptic surrogates `(a', b', c')` agreeing `a.e.` on `Ω`. -/
theorem exists_uniformlyEllipticOn_surrogate_of_entrywise_ae {ι : Type*} [Fintype ι] [DecidableEq ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ} {lam : ℝ}
    (ha : ∀ i j, MemLp (fun x ↦ a x i j) ⊤ (mu.restrict Omega))
    (hb : ∀ i, MemLp (fun x ↦ b x i) ⊤ (mu.restrict Omega))
    (hc : MemLp c ⊤ (mu.restrict Omega)) (hlam : 0 < lam)
    (ha_ell : ∀ᵐ x ∂(mu.restrict Omega), ∀ ξ : EuclideanSpace ℝ ι,
      lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ) :
    ∃ a' b' c', a' =ᵐ[mu.restrict Omega] a ∧ b' =ᵐ[mu.restrict Omega] b ∧
      c' =ᵐ[mu.restrict Omega] c ∧ AEStronglyMeasurable a' (mu.restrict Omega) ∧
      AEStronglyMeasurable b' (mu.restrict Omega) ∧ AEStronglyMeasurable c' (mu.restrict Omega) ∧
      UniformlyEllipticOn (univ : Set (EuclideanSpace ℝ ι)) a' lam
        (max lam (∑ i, ∑ j, (eLpNorm (fun x ↦ a x i j) ⊤ (mu.restrict Omega)).toReal)) ∧
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a' lam
        (max lam (∑ i, ∑ j, (eLpNorm (fun x ↦ a x i j) ⊤ (mu.restrict Omega)).toReal)) ∧
      (∀ x, ‖b' x‖ ≤
        √(Fintype.card ι : ℝ) * ⨆ i, (eLpNorm (fun x ↦ b x i) ⊤ (mu.restrict Omega)).toReal) ∧
      (∀ x, |c' x| ≤ (eLpNorm c ⊤ (mu.restrict Omega)).toReal) := by
  obtain ⟨hM, hb_ub⟩ := entrywise_b_ae_ub hb
  obtain ⟨a', b', c', ha', hb', hc', ham, hbm, hcm, hellU, hellΩ, hbpt, hcpt, -⟩ :=
    exists_uniformlyEllipticOn_surrogate_core
      (aestronglyMeasurable_matrix_of_entrywise fun i j ↦ (ha i j).aestronglyMeasurable)
      (aestronglyMeasurable_euclidean_of_entrywise fun i ↦ (hb i).aestronglyMeasurable)
      hc.aestronglyMeasurable hlam ha_ell (entrywise_ae_ub ha)
      (mul_nonneg (Real.sqrt_nonneg _) hM) hb_ub ENNReal.toReal_nonneg
      ((ae_norm_le_toReal_eLpNorm_top hc).mono fun _ hx ↦ by simpa [Real.norm_eq_abs] using hx)
  exact ⟨a', b', c', ha', hb', hc', ham, hbm, hcm, hellU, hellΩ, hbpt, hcpt⟩

/-- **Gårding's inequality (entrywise `L^∞` coefficients).**
For `u ∈ W^{1,2}_0(Ω, μ)` on `Ω ⊆ ℝᵈ`, yields the explicit-constant Gårding inequality using the
entrywise essential supremum `⨆ i, ‖bᵢ‖_∞` (handling `d = 0` cleanly). -/
theorem garding_inequality_entrywise_ae {d : ℕ} {mu : Measure (EuclideanSpace ℝ (Fin d))}
    [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {lam : ℝ} (ha : ∀ i j, MemLp (fun x ↦ a x i j) ⊤ (mu.restrict Omega))
    (hb : ∀ i, MemLp (fun x ↦ b x i) ⊤ (mu.restrict Omega))
    (hc : MemLp c ⊤ (mu.restrict Omega)) (hlam : 0 < lam)
    (ha_ell : ∀ᵐ x ∂(mu.restrict Omega), ∀ ξ : EuclideanSpace ℝ (Fin d),
      lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ) (u : W1p0 mu Omega 2) :
    lam / 2 * ‖u‖ ^ 2 ≤ energyFormH1 a b c (u : W1p mu Omega 2) (u : W1p mu Omega 2) +
      (lam / 2 + (eLpNorm c ⊤ (mu.restrict Omega)).toReal +
        (d : ℝ) * (⨆ i, (eLpNorm (fun x ↦ b x i) ⊤ (mu.restrict Omega)).toReal) ^ 2 /
          (2 * lam)) *
        ‖W1p.value (u : W1p mu Omega 2)‖ ^ 2 := by
  obtain ⟨hM, hb_ub⟩ := entrywise_b_ae_ub hb
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hgard⟩ :=
    exists_uniformlyEllipticOn_surrogate_core
      (aestronglyMeasurable_matrix_of_entrywise fun i j ↦ (ha i j).aestronglyMeasurable)
      (aestronglyMeasurable_euclidean_of_entrywise fun i ↦ (hb i).aestronglyMeasurable)
      hc.aestronglyMeasurable hlam ha_ell (entrywise_ae_ub ha)
      (mul_nonneg (Real.sqrt_nonneg _) hM) hb_ub ENNReal.toReal_nonneg
      ((ae_norm_le_toReal_eLpNorm_top hc).mono fun _ hx ↦ by simpa [Real.norm_eq_abs] using hx)
  have hu := hgard (u : W1p mu Omega 2)
  rw [Submodule.norm_coe, mul_pow, Fintype.card_fin, Real.sq_sqrt (Nat.cast_nonneg d)] at hu
  linarith

/-- Entrywise `MemLp · ⊤` follows from `MemLp · ⊤` in the `Matrix.Norms.Elementwise` norm. -/
theorem memLp_entrywise_of_memLp_elementwise
    {α ι : Type*} [MeasurableSpace α] [Fintype ι] {ν : Measure α} {a : α → Matrix ι ι ℝ}
    (ha : open scoped Matrix.Norms.Elementwise in MemLp a ⊤ ν) :
    ∀ i j, MemLp (fun x ↦ a x i j) ⊤ ν := by
  open scoped Matrix.Norms.Elementwise in
  intro i j; have hcont : Continuous (fun M : Matrix ι ι ℝ ↦ M i j) := by fun_prop
  exact ha.of_le_mul (c := 1) (hcont.comp_aestronglyMeasurable ha.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by
      simpa only [one_mul] using Matrix.norm_apply_le_norm (a x) (i := i) (j := j))

/-- Entrywise `MemLp · ⊤` follows from `MemLp · ⊤` in the `Matrix.Norms.Frobenius` norm. -/
theorem memLp_entrywise_of_memLp_frobenius
    {α ι : Type*} [MeasurableSpace α] [Fintype ι] {ν : Measure α} {a : α → Matrix ι ι ℝ}
    (ha : open scoped Matrix.Norms.Frobenius in MemLp a ⊤ ν) :
    ∀ i j, MemLp (fun x ↦ a x i j) ⊤ ν := by
  open scoped Matrix.Norms.Frobenius in
  intro i j; have hcont : Continuous (fun M : Matrix ι ι ℝ ↦ M i j) := by fun_prop
  exact ha.of_le_mul (c := 1) (hcont.comp_aestronglyMeasurable ha.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by
      simpa only [one_mul] using Matrix.norm_apply_le_frobenius_norm (a x) i j)

/-- On a bounded open set `Ω ⊆ ℝᵈ` (`d ≥ 1`), an `a.e.` uniformly elliptic operator with zero
`a.e.` drift and `a.e.` nonnegative bounded mass `c` has a coercive energy form on `H¹₀(Ω)`. -/
theorem isCoercive_energyFormH1L0_of_zero_drift_ae
    {d : ℕ} (hd : 0 < d) {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {lam : ℝ} (ha : open scoped Matrix.Norms.L2Operator in MemLp a ⊤ (volume.restrict Omega))
    (hb_zero : b =ᵐ[volume.restrict Omega] 0) (hc : MemLp c ⊤ (volume.restrict Omega))
    (hlam : 0 < lam)
    (ha_ell : ∀ᵐ x ∂(volume.restrict Omega), ∀ ξ : EuclideanSpace ℝ (Fin d),
      lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (hc_nonneg : ∀ᵐ x ∂(volume.restrict Omega), 0 ≤ c x)
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (volume.restrict Omega)) :
    IsCoercive (energyFormH1L0 hcoeff) := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨a', -, c', ha', -, hc', ham, -, -, _, hellΩ, -, hcpt⟩ :=
    exists_uniformlyEllipticOn_surrogate_of_ae ha
      (MemLp.zero : MemLp (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ⊤ _)
      hc hlam ha_ell
  let c'' : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ max (c' x) 0
  have hc''_ae : c'' =ᵐ[volume.restrict Omega] c := by
    filter_upwards [hc', hc_nonneg] with x hx hnn
    have hcx : c' x = c x := hx; simp only [c'', hcx, max_eq_left hnn]
  have hc''_nn : ∀ x, 0 ≤ c'' x := fun x ↦ le_max_right _ _
  have hc''_bd : ∀ x, ‖c'' x‖ ≤ (eLpNorm c ⊤ (volume.restrict Omega)).toReal := fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hc''_nn x)]
    exact max_le ((le_abs_self _).trans (hcpt x)) ENNReal.toReal_nonneg
  cases d with
  | zero => exact absurd hd (lt_irrefl 0)
  | succ n =>
    obtain ⟨R, hR⟩ := hOmega.subset_ball_lt 0 0
    refine isCoercive_energyFormH1L0 hcoeff (C := lam / ((2 * R) ^ 2 + 1)) (by positivity)
      fun w ↦ ?_
    rw [energyFormH1_congr_ae ha'.symm hb_zero hc''_ae.symm _ _, ← Submodule.norm_coe w]
    exact hellΩ.div_mul_norm_sq_le_energyFormH1_self_of_zero_drift ham
      (hc.aestronglyMeasurable.congr hc''_ae.symm) (fun _ _ ↦ rfl) (fun x _ ↦ hc''_bd x)
      (fun x _ ↦ hc''_nn x) (W1p.norm_value_le_mul_norm_gradient_of_subset_ball hR.2 w.2)

end CongruenceAndRegularization

/-! ### Section 3: Abstract Hilbert-Space Gårding–Fredholm Spectral and Resolvent Bounds -/

section AbstractGardingSpectrum

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Abstract Gårding spectral structure relative to a compact embedding.**
For a bounded bilinear form `B` on a real Hilbert space `V` satisfying Gårding's inequality
`C₀ ‖w‖² ≤ B w w + γ₀ ‖J w‖²` with compact `J : V →L[ℝ] H`, the set `S` of real generalized
eigenvalues is countable, contained in `(-γ₀, ∞)`, and has finite intersection with `(-∞, C]` for
every `C ∈ ℝ`. -/
theorem spectrum_of_garding
    {B : V →L[ℝ] V →L[ℝ] ℝ} {J : V →L[ℝ] H} (hJ : IsCompactOperator J)
    {C₀ γ₀ : ℝ} (hC₀ : 0 < C₀) (hB : ∀ w : V, C₀ * ‖w‖ ^ 2 ≤ B w w + γ₀ * ‖J w‖ ^ 2) :
    let S : Set ℝ := {s : ℝ | ∃ u : V, u ≠ 0 ∧ ∀ v : V, B u v = s * ⟪J u, J v⟫_ℝ}
    S.Countable ∧ S ⊆ Set.Ioi (-γ₀) ∧ (∀ C : ℝ, (S ∩ Set.Iic C).Finite) := by
  intro S
  let B₀ := B + γ₀ • ((ContinuousLinearMap.toSesqForm J).comp J : V →L[ℝ] V →L[ℝ] ℝ)
  have hB₀ : IsCoercive B₀ := isCoercive_add_smul_toSesqForm_comp_of_garding hC₀ hB
  obtain ⟨C₀', hC₀', hlow₀⟩ := id hB₀
  have hB₀_pos : ∀ {u : V}, u ≠ 0 → 0 < B₀ u u := fun {u} hu ↦
    (mul_pos (mul_pos hC₀' (norm_pos_iff.mpr hu)) (norm_pos_iff.mpr hu)).trans_le (hlow₀ u)
  let K := hB₀.formPerturbationOperator J
  have hK : IsCompactOperator K := hB₀.isCompactOperator_formPerturbationOperator hJ
  have hB₀_eq : ∀ u v : V, B₀ u v = B u v + γ₀ * ⟪J u, J v⟫_ℝ := fun u v ↦ by
    simp only [B₀, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSesqForm_apply_coe, innerSL_apply_apply, smul_eq_mul]
  have hS_gt : S ⊆ Set.Ioi (-γ₀) := by
    rintro s ⟨u, hu, heq⟩; have hpos : 0 < B₀ u u := hB₀_pos hu
    have heq0 : B₀ u u = (γ₀ + s) * ‖J u‖ ^ 2 := by
      rw [hB₀_eq, heq u, real_inner_self_eq_norm_sq]; ring
    rw [heq0] at hpos; exact mem_Ioi.mpr (by linarith [pos_of_mul_pos_left hpos (sq_nonneg _)])
  have hS_eigen : ∀ s : ℝ, s ∈ S → (γ₀ + s)⁻¹ ∈ spectrum ℝ K ∧ 0 < (γ₀ + s)⁻¹ := by
    intro s hs; have hsum_pos : 0 < γ₀ + s := by linarith [mem_Ioi.mp (hS_gt hs)]
    obtain ⟨u, hu, heq⟩ := hs
    have hKeq : K u = (γ₀ + s)⁻¹ • u := by
      have hdiff : ∀ v : V, B₀ (u - (γ₀ + s) • K u) v = 0 := fun v ↦ by
        rw [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul,
          hB₀.apply_formPerturbationOperator J u v, hB₀_eq, heq v]; ring
      have hzero : u - (γ₀ + s) • K u = 0 := by by_contra hne; exact (hB₀_pos hne).ne' (hdiff _)
      conv_rhs => rw [sub_eq_zero.mp hzero]
      rw [smul_smul, inv_mul_cancel₀ hsum_pos.ne', one_smul]
    exact ⟨(hK.hasEigenvalue_iff_mem_spectrum (inv_ne_zero hsum_pos.ne')).mp
      (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hKeq, hu⟩),
      inv_pos.mpr hsum_pos⟩
  refine ⟨?_, hS_gt, fun C ↦ ?_⟩
  · refine (hK.countable_spectrum.image fun μ : ℝ ↦ μ⁻¹ - γ₀).mono fun s hs ↦ ?_
    refine ⟨(γ₀ + s)⁻¹, (hS_eigen s hs).1, ?_⟩; dsimp only; rw [inv_inv]; ring
  · rcases le_or_gt C (-γ₀) with hC | hC
    · exact finite_empty.subset fun s ⟨hs, hsC⟩ ↦ by
        linarith [mem_Ioi.mp (hS_gt hs), mem_Iic.mp hsC]
    · refine ((hK.finite_spectrum_norm_ge (inv_pos.mpr (by linarith : 0 < γ₀ + C))).image
        (fun μ : ℝ ↦ μ⁻¹ - γ₀)).subset ?_
      rintro s ⟨hs, hsC⟩; obtain ⟨hmem, hpos⟩ := hS_eigen s hs
      have hle : (γ₀ + C)⁻¹ ≤ (γ₀ + s)⁻¹ :=
        inv_anti₀ (by linarith [mem_Ioi.mp (hS_gt hs)]) (by linarith [mem_Iic.mp hsC])
      exact ⟨(γ₀ + s)⁻¹, ⟨hmem, by rwa [Real.norm_eq_abs, abs_of_pos hpos]⟩,
        by dsimp only; rw [inv_inv]; ring⟩

/-- **Abstract uniform resolvent bound for a Gårding form with trivial left kernel.**
If `B` satisfies Gårding's inequality relative to a compact map `J : V →L[ℝ] H` and has trivial
left kernel, then there exists `C > 0` such that `‖u‖ ≤ C M` whenever `|B u v| ≤ M ‖v‖` for all
`v : V`. -/
theorem resolvent_bound_of_garding
    {B : V →L[ℝ] V →L[ℝ] ℝ} {J : V →L[ℝ] H} (hJ : IsCompactOperator J)
    {C₀ β : ℝ} (hC₀ : 0 < C₀) (hB : ∀ w : V, C₀ * ‖w‖ ^ 2 ≤ B w w + β * ‖J w‖ ^ 2)
    (hker : ∀ u : V, (∀ v : V, B u v = 0) → u = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : V) (M : ℝ), 0 ≤ M → (∀ v : V, |B u v| ≤ M * ‖v‖) → ‖u‖ ≤ C * M := by
  let A : V →L[ℝ] V := InnerProductSpace.continuousLinearMapOfBilin B
  have hfred := hJ.isFredholm_continuousLinearMapOfBilin_of_garding hC₀ hB
  have hidx := hJ.index_continuousLinearMapOfBilin_eq_zero_of_garding hC₀ hB
  have hAker : LinearMap.ker (A : V →ₗ[ℝ] V) = ⊥ := by
    rw [LinearMap.ker_eq_bot']; intro u hu; refine hker u fun v ↦ ?_
    rw [← InnerProductSpace.continuousLinearMapOfBilin_apply]
    have hu' : A u = 0 := hu; rw [hu', inner_zero_left]
  have hinv := hfred.isInvertible_of_index_eq_zero hidx (.inl hAker)
  refine ⟨max ‖A.inverse‖ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun u M hM hbd ↦ ?_⟩
  have hAu_le : ‖A u‖ ≤ M := by
    by_cases h0 : ‖A u‖ = 0
    · rwa [h0]
    · have hsq : ‖A u‖ * ‖A u‖ ≤ M * ‖A u‖ := by
        rw [← sq, ← real_inner_self_eq_norm_sq, InnerProductSpace.continuousLinearMapOfBilin_apply]
        exact (le_abs_self _).trans (hbd (A u))
      exact le_of_mul_le_mul_right hsq (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
  calc ‖u‖ = ‖A.inverse (A u)‖ := congrArg norm (hinv.inverse_apply_self u).symm
    _ ≤ ‖A.inverse‖ * ‖A u‖ := A.inverse.le_opNorm _
    _ ≤ max ‖A.inverse‖ 1 * M :=
        mul_le_mul (le_max_left _ _) hAu_le (norm_nonneg _)
          (le_trans zero_le_one (le_max_right _ _))

end AbstractGardingSpectrum

end EllipticPDE
