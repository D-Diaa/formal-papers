module

public import TauCeti.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Pseudodifferential.SchwartzMapping
public import TauCeti.Analysis.Pseudodifferential.Symbol.Map
public import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz

import PaperLib.Analysis.PseudodifferentialHyperbolic.Garding.UniformCalculus

/-!
# Quadratic Pairing Linearity and Hilbert-Bundle Gram-Sum Gårding Inequality

This module establishes additivity, subtraction, and finite-sum linearity for the quantized
quadratic pairing `∫ ⟪Op(a) u, u⟫`, derives the exact Gram-sum quadratic identity modulo an
order-`-1` uniform remainder for order-zero symbols of the form `B_k = B_{k,∞} + S_k` with
compactly supported `S_k`, and proves the Hilbert-bundle Gram-sum Gårding inequality on Schwartz
space.

## Main declarations

* `TauCeti.Symbol.integral_inner_quantize_add`, `TauCeti.Symbol.integral_inner_quantize_sub`,
  `TauCeti.Symbol.integral_inner_quantize_sum`: additivity, subtraction, and finite-sum linearity
  of the quantized quadratic pairing `∫ ⟪Op(a) u, u⟫` for uniform symbols.
* `TauCeti.Symbol.exists_gram_sum_norm_sq_eq_re_integral_add_remainder`: exact Gram-sum quadratic
  identity modulo an order-`-1` uniform remainder.
* `TauCeti.Symbol.garding_gram_sum`: Hilbert-bundle Gram-sum Gårding inequality on Schwartz space.
-/

public section

noncomputable section

open MeasureTheory FourierTransform Finset
open scoped InnerProductSpace SchwartzMap BesselPotentialSpace

namespace TauCeti.Symbol

section Garding

/-- Additivity of the quantized quadratic pairing `∫ ⟪Op(a + b) u, u⟫` for uniform symbols. -/
theorem integral_inner_quantize_add {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {m : ℝ} {a b : Symbol n V V m} (ha : a.IsUniform)
    (hb : b.IsUniform) (u : 𝓢(CoordinateSpace n, V)) :
    ∫ x, ⟪quantizeSchwartzValue (a + b).coefficient u x, u x⟫_ℂ =
      (∫ x, ⟪quantizeSchwartzValue a.coefficient u x, u x⟫_ℂ) +
        ∫ x, ⟪quantizeSchwartzValue b.coefficient u x, u x⟫_ℂ := by
  have hint {c : Symbol n V V m} (hc : c.IsUniform) :
      Integrable fun x ↦ ⟪quantizeSchwartzValue c.coefficient u x, u x⟫_ℂ := by
    refine (L2.integrable_inner (𝕜 := ℂ) ((quantizeUniformCLM c hc u).toLp 2 volume)
      (u.toLp 2 volume)).congr ?_
    filter_upwards [(quantizeUniformCLM c hc u).coeFn_toLp 2 volume, u.coeFn_toLp 2 volume]
      with x h₁ h₂; rw [h₁, h₂, quantizeUniformCLM_apply]
  rw [← integral_add (hint ha) (hint hb)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
  have h := DFunLike.congr_fun (DFunLike.congr_fun (quantizeUniformCLM_add ha hb) u) x
  simp only [quantizeUniformCLM_apply, add_apply] at h; rw [h, inner_add_left]

/-- Subtraction formula for the quantized quadratic pairing `∫ ⟪Op(a - b) u, u⟫` of uniform
symbols. -/
theorem integral_inner_quantize_sub {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {m : ℝ} {a b : Symbol n V V m} (ha : a.IsUniform)
    (hb : b.IsUniform) (u : 𝓢(CoordinateSpace n, V)) :
    ∫ x, ⟪quantizeSchwartzValue (a - b).coefficient u x, u x⟫_ℂ =
      (∫ x, ⟪quantizeSchwartzValue a.coefficient u x, u x⟫_ℂ) -
        ∫ x, ⟪quantizeSchwartzValue b.coefficient u x, u x⟫_ℂ := by
  have h := integral_inner_quantize_add (ha.sub hb) hb u
  rw [sub_add_cancel] at h; rw [h, add_sub_cancel_right]

/-- Finite-sum linearity of the quantized quadratic pairing `∫ ⟪Op(∑ i ∈ s, a i) u, u⟫` for
uniform symbols. -/
theorem integral_inner_quantize_sum {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {ι : Type*} (s : Finset ι) {m : ℝ}
    {a : ι → Symbol n V V m} (ha : ∀ i ∈ s, (a i).IsUniform) (u : 𝓢(CoordinateSpace n, V)) :
    ∫ x, ⟪quantizeSchwartzValue (∑ i ∈ s, a i).coefficient u x, u x⟫_ℂ =
      ∑ i ∈ s, ∫ x, ⟪quantizeSchwartzValue (a i).coefficient u x, u x⟫_ℂ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      integral_inner_quantize_add (ha i (mem_insert_self i s))
        (isUniform_sum s fun j hj ↦ ha j (mem_insert_of_mem hj)) u,
      ih fun j hj ↦ ha j (mem_insert_of_mem hj)]

private lemma re_ofReal_mul_inner_self {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (c : ℝ) (x : U) : ((c : ℂ) * ⟪x, x⟫_ℂ).re = c * ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K, sq, sq]
  simp only [RCLike.ofReal_eq_complex_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, zero_mul]

private lemma integral_re_inner_const_id {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (c : ℝ) (u : 𝓢(CoordinateSpace n, V)) :
    (∫ x, ⟪quantizeSchwartzValue
      (Symbol.const ((c : ℂ) • ContinuousLinearMap.id ℂ V)).coefficient u x, u x⟫_ℂ).re =
      c * ‖u.toLp 2 volume‖ ^ 2 := by
  rw [show ∫ x, ⟪quantizeSchwartzValue
      (Symbol.const ((c : ℂ) • ContinuousLinearMap.id ℂ V)).coefficient u x, u x⟫_ℂ =
      (c : ℂ) * ⟪u.toLp 2 volume, u.toLp 2 volume⟫_ℂ by
    rw [SchwartzMap.inner_toL2_toL2_eq (μ := volume), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
    rw [← quantizeUniformCLM_apply _ (isUniform_const _), quantizeUniformCLM_const,
      SchwartzMap.postcompCLM_apply, smul_apply, ContinuousLinearMap.id_apply, inner_smul_left,
      Complex.conj_ofReal], re_ofReal_mul_inner_self]

section GramSum

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

private def gramTerm (B : Symbol n V W 0) : Symbol n V V 0 :=
  Symbol.inclusion (zero_add (0 : ℝ)).le ((B.map ContinuousLinearMap.adjointRealCLM).comp B)

private lemma isUniform_gramTerm {B : Symbol n V W 0} (hB : B.IsUniform) : (gramTerm B).IsUniform :=
  ((hB.map ContinuousLinearMap.adjointRealCLM).comp hB).inclusion (zero_add (0 : ℝ)).le

private lemma single_gram_norm_sq_eq {B_inf : V →L[ℂ] W} {S : Symbol n V W 0}
    (hS : S.HasCompactSpatialSupport) :
    ∃ r : Symbol n V V (-1), r.IsUniform ∧ ∀ u : 𝓢(CoordinateSpace n, V),
      ‖(quantizeUniformCLM (Symbol.const B_inf + S)
          ((isUniform_const B_inf).add hS.isUniform) u).toLp 2 volume‖ ^ 2 =
        (∫ x, ⟪quantizeSchwartzValue (gramTerm (Symbol.const B_inf + S)).coefficient u x,
          u x⟫_ℂ).re + (∫ x, ⟪quantizeSchwartzValue r.coefficient u x, u x⟫_ℂ).re := by
  have h00 : (0 : ℝ) + 0 ≤ 0 := by norm_num
  have h10 : (-1 : ℝ) + 0 ≤ -1 := by norm_num
  have h010 : (0 : ℝ) + 0 - (1 : ℕ) ≤ -1 := by norm_num
  have h01 : (0 : ℝ) - (1 : ℕ) ≤ -1 := by norm_num
  have hm10 : (-1 : ℝ) ≤ 0 := by norm_num
  let B : Symbol n V W 0 := Symbol.const B_inf + S
  have hB : B.IsUniform := (isUniform_const B_inf).add hS.isUniform
  let S_dag : Symbol n W V 0 := S.map ContinuousLinearMap.adjointRealCLM
  let d : Symbol n W V (-1) := Symbol.inclusion h01 (S.adjointRemainder hS 1)
  have hd : d.IsUniform := (isUniform_adjointRemainder hS 1).inclusion h01
  let r : Symbol n V V (-1) := Symbol.inclusion h10 (d.comp (Symbol.const B_inf)) +
    Symbol.inclusion h010 (S_dag.sharpRemainder S hS 1) + Symbol.inclusion h10 (d.sharp S hS)
  have hr : r.IsUniform := (((hd.comp (isUniform_const B_inf)).inclusion h10).add
    (((hS.map ContinuousLinearMap.adjointRealCLM).isUniform.sharpRemainder hS 1).inclusion
      h010)).add ((hd.sharp hS).inclusion h10)
  refine ⟨r, hr, fun u ↦ ?_⟩
  let Bu := quantizeUniformCLM B hB u
  let B0u := quantizeUniformCLM (Symbol.const B_inf) (isUniform_const B_inf) u
  let Su := quantizeUniformCLM S hS.isUniform u
  have hBu_lp : Bu.toLp 2 volume = B0u.toLp 2 volume + Su.toLp 2 volume := by
    refine Lp.ext ?_
    filter_upwards [Bu.coeFn_toLp 2 volume, Lp.coeFn_add (B0u.toLp 2 volume) (Su.toLp 2 volume),
      B0u.coeFn_toLp 2 volume, Su.coeFn_toLp 2 volume] with x h₁ h₂ h₃ h₄
    rw [h₁, h₂, Pi.add_apply, h₃, h₄]
    exact DFunLike.congr_fun
      (DFunLike.congr_fun (quantizeUniformCLM_add (isUniform_const B_inf) hS.isUniform) u) x
  have hB0_apply (v : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
      quantizeUniformCLM (Symbol.const B_inf) (isUniform_const B_inf) v x = B_inf (v x) := by
    rw [quantizeUniformCLM_const, SchwartzMap.postcompCLM_apply]
  have hadj_symm (v : 𝓢(CoordinateSpace n, W)) :
      ∫ x, ⟪v x, quantizeSchwartzValue S.coefficient u x⟫_ℂ =
        ∫ x, ⟪quantizeSchwartzValue (S.adjoint hS).coefficient v x, u x⟫_ℂ := by
    calc ∫ x, ⟪v x, quantizeSchwartzValue S.coefficient u x⟫_ℂ
        = starRingEnd ℂ (∫ x, ⟪quantizeSchwartzValue S.coefficient u x, v x⟫_ℂ) := by
          rw [← integral_conj]
          exact integral_congr_ae (.of_forall fun _ ↦ (inner_conj_symm _ _).symm)
      _ = _ := by
          rw [integral_inner_quantizeSchwartzValue_adjoint S hS u v, ← integral_conj]
          exact integral_congr_ae (.of_forall fun _ ↦ inner_conj_symm _ _)
  let Q₁ : Symbol n V V 0 := Symbol.const (B_inf.adjoint.comp B_inf)
  let Q₂ : Symbol n V V 0 := Symbol.inclusion h00 ((Symbol.const B_inf.adjoint).comp S)
  let Q₃ : Symbol n V V 0 := Symbol.inclusion h00 ((S.adjoint hS).comp (Symbol.const B_inf))
  let Q₄ : Symbol n V V 0 := Symbol.inclusion h00 ((S.adjoint hS).sharp S hS)
  have ht1 : ∫ x, ⟪B0u x, B0u x⟫_ℂ = ∫ x, ⟪quantizeSchwartzValue Q₁.coefficient u x, u x⟫_ℂ :=
    integral_congr_ae (.of_forall fun x ↦ by
      dsimp only [B0u, Q₁]; rw [hB0_apply, ← quantizeUniformCLM_apply _ (isUniform_const _),
        quantizeUniformCLM_const, SchwartzMap.postcompCLM_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_inner_left])
  have ht2 : ∫ x, ⟪Su x, B0u x⟫_ℂ = ∫ x, ⟪quantizeSchwartzValue Q₂.coefficient u x, u x⟫_ℂ :=
    integral_congr_ae (.of_forall fun x ↦ by
      dsimp only [B0u, Su, Q₂]
      have hcl : quantizeSchwartzValue ((Symbol.const B_inf.adjoint).comp S).coefficient u x =
          B_inf.adjoint (quantizeSchwartzValue S.coefficient u x) := by
        rw [quantizeSchwartzValue_def, quantizeSchwartzValue_def,
          ← B_inf.adjoint.integral_comp_comm]
        · exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; simp [Circle.smul_def])
        · exact integrable_quantizeSchwartzValue_integrand
            (S.continuous_coefficient_slice x).aestronglyMeasurable
            (S.exists_bound_coefficient_slice x).choose_spec.2 (𝓕 u)
      rw [hB0_apply, quantizeUniformCLM_apply, coefficient_inclusion, hcl,
        ContinuousLinearMap.adjoint_inner_left])
  have ht3 : ∫ x, ⟪B0u x, Su x⟫_ℂ = ∫ x, ⟪quantizeSchwartzValue Q₃.coefficient u x, u x⟫_ℂ := by
    simp_rw [show ∀ x, Su x = quantizeSchwartzValue S.coefficient u x from
      quantizeUniformCLM_apply S hS.isUniform u]
    rw [hadj_symm B0u]; refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only [B0u, Q₃]
    have hb : (fun _ : CoordinateSpace n ↦ B_inf).HasTemperateGrowth := .const B_inf
    have heq : quantizeUniformCLM (Symbol.const B_inf) (isUniform_const B_inf) u =
        quantizeFrequencyCLM (fun _ ↦ B_inf) u := by
      ext y; rw [quantizeUniformCLM_apply, ← quantizeSchwartzValue_comp_snd hb]
      exact quantizeSchwartzValue_congr_left (fun _ ↦ coefficient_const B_inf _) u
    rw [coefficient_inclusion, heq, quantizeSchwartzValue_quantizeFrequencyCLM hb]
    congr 1
    exact (quantizeSchwartzValue_congr_left (fun p ↦ by
      rw [coefficient_comp, coefficient_const]) u).symm
  have ht4 : ∫ x, ⟪Su x, Su x⟫_ℂ = ∫ x, ⟪quantizeSchwartzValue Q₄.coefficient u x, u x⟫_ℂ := by
    rw [show ∫ x, ⟪Su x, Su x⟫_ℂ = ∫ x, ⟪Su x, quantizeSchwartzValue S.coefficient u x⟫_ℂ from
      integral_congr_ae (.of_forall fun x ↦ by dsimp only [Su]; rw [quantizeUniformCLM_apply]),
      hadj_symm Su]
    refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only [Su, Q₄]
    have hcomp := DFunLike.congr_fun
      (DFunLike.congr_fun (quantizeUniformCLM_sharp (isUniform_adjoint S hS) hS) u) x
    simp only [ContinuousLinearMap.comp_apply, quantizeUniformCLM_apply] at hcomp
    rw [coefficient_inclusion, ← hcomp]
  have hQ_eq : Q₁ + Q₂ + Q₃ + Q₄ = gramTerm B + Symbol.inclusion hm10 r := by
    ext1; funext p
    have h_adj : S.adjoint hS = S_dag + Symbol.inclusion hm10 d := Symbol.ext (funext fun q ↦ by
      simpa only [coefficient_add, coefficient_inclusion, Pi.add_apply, S_dag, d] using
        congrArg (fun X ↦ X.coefficient q) (S.adjoint_eq_map_add_adjointRemainder_one hS))
    have h_sh : (S.adjoint hS).sharp S hS =
        S_dag.sharp S hS + Symbol.inclusion (by linarith) (d.sharp S hS) := by
      rw [h_adj, add_sharp, inclusion_sharp]
    have h1 := congrArg (fun X ↦ X.coefficient p) h_sh
    have h2 := congrArg (fun X ↦ X.coefficient p) (S_dag.sharp_eq_comp_add_sharpRemainder_one hS)
    have h3 := congrArg (fun X ↦ X.coefficient p) h_adj
    simp only [coefficient_add, coefficient_inclusion, coefficient_comp, Pi.add_apply] at h1 h2 h3
    dsimp only [Q₁, Q₂, Q₃, Q₄, gramTerm, B, r]
    simp only [coefficient_add, coefficient_inclusion, coefficient_comp, coefficient_const,
      coefficient_map, ContinuousLinearMap.adjointRealCLM_apply, Pi.add_apply, map_add, h1, h2, h3]
    dsimp only [S_dag]; simp only [coefficient_map, ContinuousLinearMap.adjointRealCLM_apply,
      ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]; abel
  have hsum_int : (∫ x, ⟪B0u x, B0u x⟫_ℂ) + (∫ x, ⟪Su x, B0u x⟫_ℂ) +
      (∫ x, ⟪B0u x, Su x⟫_ℂ) + (∫ x, ⟪Su x, Su x⟫_ℂ) =
      (∫ x, ⟪quantizeSchwartzValue (gramTerm B).coefficient u x, u x⟫_ℂ) +
        ∫ x, ⟪quantizeSchwartzValue r.coefficient u x, u x⟫_ℂ := by
    have hQ₁ : Q₁.IsUniform := isUniform_const _
    have hQ₂ : Q₂.IsUniform := ((isUniform_const _).comp hS.isUniform).inclusion h00
    have hQ₃ : Q₃.IsUniform := ((isUniform_adjoint S hS).comp (isUniform_const _)).inclusion h00
    have hQ₄ : Q₄.IsUniform := ((isUniform_adjoint S hS).sharp hS).inclusion h00
    rw [ht1, ht2, ht3, ht4, ← integral_inner_quantize_add hQ₁ hQ₂ u,
      ← integral_inner_quantize_add (hQ₁.add hQ₂) hQ₃ u,
      ← integral_inner_quantize_add ((hQ₁.add hQ₂).add hQ₃) hQ₄ u, hQ_eq,
      integral_inner_quantize_add (isUniform_gramTerm hB) (hr.inclusion hm10) u,
      coefficient_inclusion]
  rw [show (‖Bu.toLp 2 volume‖ ^ 2 : ℝ) = (⟪Bu.toLp 2 volume, Bu.toLp 2 volume⟫_ℂ).re by
      simpa using (re_ofReal_mul_inner_self 1 (Bu.toLp 2 volume)).symm,
    show ⟪Bu.toLp 2 volume, Bu.toLp 2 volume⟫_ℂ =
      (∫ x, ⟪B0u x, B0u x⟫_ℂ) + (∫ x, ⟪Su x, B0u x⟫_ℂ) +
      (∫ x, ⟪B0u x, Su x⟫_ℂ) + (∫ x, ⟪Su x, Su x⟫_ℂ) by
      rw [hBu_lp]; simp only [inner_add_left, inner_add_right, SchwartzMap.inner_toL2_toL2_eq]
      ring, hsum_int, Complex.add_re]

/-- Exact Gram-sum quadratic identity modulo an order-`-1` uniform remainder. -/
theorem exists_gram_sum_norm_sq_eq_re_integral_add_remainder {ι : Type*} [Fintype ι]
    (B_inf : ι → V →L[ℂ] W) (S : ι → Symbol n V W 0)
    (hS : ∀ k, (S k).HasCompactSpatialSupport) (c₀ : ℝ) :
    let B := fun k ↦ Symbol.const (B_inf k) + S k
    let P := Symbol.const ((c₀ : ℂ) • ContinuousLinearMap.id ℂ V) +
      ∑ k : ι, Symbol.inclusion (zero_add (0 : ℝ)).le
        (((B k).map ContinuousLinearMap.adjointRealCLM).comp (B k))
    ∃ r : Symbol n V V (-1), r.IsUniform ∧ ∀ u : 𝓢(CoordinateSpace n, V),
      ∑ k : ι, ‖(quantizeUniformCLM (B k)
          ((isUniform_const (B_inf k)).add (hS k).isUniform) u).toLp 2‖ ^ 2 =
        (∫ x, ⟪quantizeSchwartzValue
          (P - Symbol.const ((c₀ : ℂ) • ContinuousLinearMap.id ℂ V)).coefficient u x, u x⟫_ℂ).re +
        (∫ x, ⟪quantizeSchwartzValue r.coefficient u x, u x⟫_ℂ).re := by
  intro B P; choose r_k hr_k h_eq using fun k ↦ single_gram_norm_sq_eq (B_inf := B_inf k) (hS k)
  let r : Symbol n V V (-1) := ∑ k : ι, r_k k
  refine ⟨r, isUniform_sum Finset.univ fun k _ ↦ hr_k k, fun u ↦ ?_⟩
  have hG : ∀ k ∈ (Finset.univ : Finset ι), (gramTerm (B k)).IsUniform := fun k _ ↦
    isUniform_gramTerm ((isUniform_const (B_inf k)).add (hS k).isUniform)
  calc ∑ k : ι, ‖(quantizeUniformCLM (B k)
          ((isUniform_const (B_inf k)).add (hS k).isUniform) u).toLp 2 volume‖ ^ 2
      = (∑ k : ι, (∫ x, ⟪quantizeSchwartzValue (gramTerm (B k)).coefficient u x, u x⟫_ℂ).re) +
          ∑ k : ι, (∫ x, ⟪quantizeSchwartzValue (r_k k).coefficient u x, u x⟫_ℂ).re := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ h_eq k u
    _ = (∫ x, ⟪quantizeSchwartzValue (∑ k : ι, gramTerm (B k)).coefficient u x, u x⟫_ℂ).re +
          (∫ x, ⟪quantizeSchwartzValue r.coefficient u x, u x⟫_ℂ).re := by
        rw [integral_inner_quantize_sum Finset.univ hG u,
          integral_inner_quantize_sum Finset.univ (fun k _ ↦ hr_k k) u,
          Complex.re_sum, Complex.re_sum]
    _ = _ := by rw [show P - Symbol.const ((c₀ : ℂ) • ContinuousLinearMap.id ℂ V) =
        ∑ k : ι, gramTerm (B k) from add_sub_cancel_left _ _]

/-- Hilbert-bundle Gram-sum Gårding inequality on Schwartz space. -/
theorem garding_gram_sum {ι : Type*} [Fintype ι]
    (B_inf : ι → V →L[ℂ] W) (S : ι → Symbol n V W 0)
    (hS : ∀ k, (S k).HasCompactSpatialSupport) (c₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let B := fun k ↦ Symbol.const (B_inf k) + S k
    let P := Symbol.const ((c₀ : ℂ) • ContinuousLinearMap.id ℂ V) +
      ∑ k : ι, Symbol.inclusion (zero_add (0 : ℝ)).le
        (((B k).map ContinuousLinearMap.adjointRealCLM).comp (B k))
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, V),
      (c₀ - ε) * ‖u.toLp 2‖ ^ 2 ≤ (∫ x, ⟪quantizeSchwartzValue P.coefficient u x, u x⟫_ℂ).re +
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM (-1) 2 u‖ ^ 2 := by
  intro B P
  obtain ⟨r, hr, hgram⟩ := exists_gram_sum_norm_sq_eq_re_integral_add_remainder B_inf S hS c₀
  obtain ⟨C, hC0, hC⟩ := hr.exists_abs_re_integral_inner_quantizeSchwartzValue_le hε
  refine ⟨C, hC0, fun u ↦ ?_⟩
  have hP₀_unif : (∑ k : ι, gramTerm (B k)).IsUniform := isUniform_sum Finset.univ fun k _ ↦
    isUniform_gramTerm ((isUniform_const (B_inf k)).add (hS k).isUniform)
  have hre_P : (∫ x, ⟪quantizeSchwartzValue P.coefficient u x, u x⟫_ℂ).re =
      c₀ * ‖u.toLp 2 volume‖ ^ 2 +
        (∫ x, ⟪quantizeSchwartzValue (∑ k : ι, gramTerm (B k)).coefficient u x, u x⟫_ℂ).re := by
    change (∫ x, ⟪quantizeSchwartzValue (Symbol.const ((c₀ : ℂ) • ContinuousLinearMap.id ℂ V) +
      ∑ k : ι, gramTerm (B k)).coefficient u x, u x⟫_ℂ).re = _
    rw [integral_inner_quantize_add (isUniform_const _) hP₀_unif u, Complex.add_re,
      integral_re_inner_const_id c₀ u]
  have hsum_nonneg : 0 ≤ ∑ k : ι, ‖(quantizeUniformCLM (B k)
      ((isUniform_const (B_inf k)).add (hS k).isUniform) u).toLp 2 volume‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have habs : (∫ x, ⟪quantizeSchwartzValue r.coefficient u x, u x⟫_ℂ).re ≤
      ε * ‖u.toLp 2 volume‖ ^ 2 + C * ‖SchwartzMap.toBesselPotentialSpaceCLM (-1) 2 u‖ ^ 2 :=
    (le_abs_self _).trans (hC u)
  have hgram_u : ∑ k : ι, ‖(quantizeUniformCLM (B k)
      ((isUniform_const (B_inf k)).add (hS k).isUniform) u).toLp 2 volume‖ ^ 2 =
      (∫ x, ⟪quantizeSchwartzValue
        (P - Symbol.const ((c₀ : ℂ) • ContinuousLinearMap.id ℂ V)).coefficient u x, u x⟫_ℂ).re +
        (∫ x, ⟪quantizeSchwartzValue r.coefficient u x, u x⟫_ℂ).re := hgram u
  rw [show P - Symbol.const ((c₀ : ℂ) • ContinuousLinearMap.id ℂ V) =
    ∑ k : ι, gramTerm (B k) from add_sub_cancel_left _ _] at hgram_u
  linarith

end GramSum

end Garding

end TauCeti.Symbol
