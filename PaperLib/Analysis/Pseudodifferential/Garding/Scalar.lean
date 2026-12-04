/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Pseudodifferential.Quantization
public import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz

import PaperLib.Analysis.PseudodifferentialHyperbolic.Garding.GramSum
import PaperLib.Analysis.PseudodifferentialHyperbolic.Garding.UniformCalculus
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# High-Frequency Scalar Pseudodifferential Gårding Inequality and Sharpness

This module proves the high-frequency order-zero scalar pseudodifferential Gårding inequality on
`ℝⁿ` via smooth positive-real postcomposition (`Real.sqrt`) and reduction to the Hilbert-bundle
Gram-sum Gårding inequality, and establishes sharpness of the asymptotic spatial positivity
threshold `p_∞ ≥ c₀ - ε` in positive dimension. Both results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `PaperLib.Analysis.Pseudodifferential.garding_scalar`: high-frequency order-zero scalar Gårding
  inequality on `ℝⁿ`.
* `PaperLib.Analysis.Pseudodifferential.not_exists_garding_scalar_of_lt`: sharpness of asymptotic
  spatial positivity in positive dimension when `p_∞ < c₀ - ε`.

## References

* L. Hörmander, *Pseudo-differential operators and non-elliptic boundary problems* (1966), Annals of
  Mathematics **83**(1), 129–209, doi:10.2307/1970473.
* P. D. Lax and L. Nirenberg, *On stability for difference schemes; a sharp form of Gårding's
  inequality* (1966), Communications on Pure and Applied Mathematics **19**(4), 473–492,
  doi:10.1002/cpa.3160190409.
* M. E. Taylor, *Pseudodifferential Operators* (1981), Princeton Mathematical Series **34**,
  Princeton University Press, doi:10.1515/9781400886104.
* S. Alinhac and P. Gérard, *Pseudo-differential Operators and the Nash–Moser Theorem* (2007),
  Graduate Studies in Mathematics **82**, American Mathematical Society, doi:10.1090/gsm/082.

## Tags

pseudodifferential operators, Gårding inequality, scalar symbol, asymptotic positivity
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform Metric Set TauCeti TauCeti.Symbol
open scoped ContDiff RealInnerProductSpace InnerProductSpace SchwartzMap BesselPotentialSpace

namespace PaperLib.Analysis.Pseudodifferential

section ScalarGarding

private lemma re_ofReal_mul_inner_self {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (c : ℝ) (x : U) : ((c : ℂ) * ⟪x, x⟫_ℂ).re = c * ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K, sq, sq]
  simp only [RCLike.ofReal_eq_complex_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, zero_mul]

private lemma adjoint_ofReal_smul_id (r : ℝ) :
    (((r : ℂ) • ContinuousLinearMap.id ℂ ℂ).adjoint) = (r : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
  rw [map_smulₛₗ, ContinuousLinearMap.adjoint_id, Complex.conj_ofReal]

private def bumpScalarSymbol {n : ℕ} (m c : ℝ)
    (b_x b_ξ : ContDiffBump (0 : CoordinateSpace n)) : Symbol n ℂ ℂ m :=
  Symbol.ofBoundedFrequencySupport
    (fun z ↦ (((c * b_x z.1 * b_ξ z.2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ))
    ((Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul (b_x.contDiff.comp contDiff_fst)).mul
      (b_ξ.contDiff.comp contDiff_snd))).smul contDiff_const)
    b_ξ.rOut fun _ ξ hξ ↦ by simp [b_ξ.zero_of_le_dist (by simpa using hξ)]

private lemma coefficient_bumpScalarSymbol {n : ℕ} (m c : ℝ)
    (b_x b_ξ : ContDiffBump (0 : CoordinateSpace n)) (z : CoordinateSpace n × CoordinateSpace n) :
    (bumpScalarSymbol m c b_x b_ξ).coefficient z =
      (((c * b_x z.1 * b_ξ z.2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ) := by
  simp [bumpScalarSymbol]

private lemma hasCompactSpatialSupport_bumpScalarSymbol {n : ℕ} (m c : ℝ)
    (b_x b_ξ : ContDiffBump (0 : CoordinateSpace n)) :
    (bumpScalarSymbol m c b_x b_ξ).HasCompactSpatialSupport :=
  hasCompactSpatialSupport_iff.2 ⟨closedBall 0 b_x.rOut, isCompact_closedBall _ _, fun x hx _ ↦ by
    have hb0 : b_x x = 0 := b_x.zero_of_le_dist (by
      rw [mem_closedBall_zero_iff, not_le] at hx; simpa using hx.le)
    simp [coefficient_bumpScalarSymbol, hb0]⟩

private lemma exists_postcomp_symbol {n : ℕ} {q : Symbol n ℂ ℂ 0} (hq : q.IsUniform)
    {δ : ℝ} (hδ : 0 < δ) (hlb : ∀ z, δ ≤ (q.coefficient z 1).re) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ F (Ioi 0)) :
    ∃ b : Symbol n ℂ ℂ 0,
      ∀ z, b.coefficient z = ((F (q.coefficient z 1).re : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
  let L_eval : (ℂ →L[ℂ] ℂ) →L[ℝ] ℝ :=
    Complex.reCLM.comp ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).restrictScalars ℝ)
  let L_id : ℝ →L[ℝ] (ℂ →L[ℂ] ℂ) := Complex.ofRealCLM.smulRight (ContinuousLinearMap.id ℂ ℂ)
  let q_re : Symbol n ℂ ℂ 0 := q.map (L_id.comp L_eval)
  have hq_re : q_re.IsUniform := hq.map _
  let g : CoordinateSpace n × CoordinateSpace n → ℝ := L_eval ∘ q.coefficient
  have hg : ContDiff ℝ ∞ g := L_eval.contDiff.comp q.contDiff_coefficient
  have hpos : ∀ z, 0 < g z := fun z ↦ lt_of_lt_of_le hδ (hlb z)
  obtain ⟨Cq0, _, hCq0⟩ := isUniform_iff.1 hq [] []
  have hub : ∀ z, g z ≤ Cq0 + δ := fun ⟨x, ξ⟩ ↦ by
    have h0 := hCq0 x ξ; simp only [mixedDeriv_nil_nil, List.length_nil, Nat.cast_zero, sub_zero,
      zero_div, Real.rpow_zero, mul_one] at h0
    have h1 : |g (x, ξ)| ≤ Cq0 := (Complex.abs_re_le_norm _).trans
      (((q.coefficient (x, ξ)).le_opNorm (1 : ℂ)).trans (by simpa using h0))
    linarith [le_abs_self (g (x, ξ))]
  have hchain {G : ℝ → ℝ} (hG : ContDiffOn ℝ ∞ G (Ioi 0)) {u : CoordinateSpace n → ℝ}
      (hu : ContDiff ℝ ∞ u) (hu_p : ∀ y, 0 < u y) (j : Fin n) (x : CoordinateSpace n) :
      coordinateDeriv [j] (L_id ∘ G ∘ u) x =
        (L_id (deriv G (u x))).comp (L_id (coordinateDeriv [j] u x)) := by
    have hdG : HasDerivAt G (deriv G (u x)) (u x) :=
      ((hG.contDiffAt (isOpen_Ioi.mem_nhds (hu_p x))).differentiableAt (by simp)).hasDerivAt
    rw [L_id.coordinateDeriv_comp_left [j] ((hG.comp_contDiff hu hu_p).of_le (by simp)),
      coordinateDeriv_cons, coordinateDeriv_nil, coordinateDeriv_cons, coordinateDeriv_nil,
      (hdG.comp_hasFDerivAt x (hu.differentiable (by simp) x).hasFDerivAt).fderiv]
    apply ContinuousLinearMap.ext; intro w; simp only [L_id, ContinuousLinearMap.smulRight_apply,
      Complex.ofRealCLM_apply, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, Complex.ofReal_mul, smul_eq_mul]; ring
  have hstep {G : ℝ → ℝ} (hG' : ContDiffOn ℝ ∞ (deriv G) (Ioi 0)) {ν : ℝ} {d : Symbol n ℂ ℂ ν}
      (hd : d.IsUniform) {k : ℕ} {α' β' : List (Fin n)} (hlen' : α'.length + β'.length ≤ k)
      {C₁ : List (Fin n) → List (Fin n) → ℝ}
      (hC₁ : ∀ s t : List (Fin n), s.length + t.length ≤ k → ∀ x ξ,
        ‖mixedDeriv s t (L_id ∘ deriv G ∘ g) x ξ‖ ≤
          C₁ s t * (1 + ‖ξ‖ ^ 2) ^ (((0 : ℝ) - t.length) / 2)) :
      ∃ C : ℝ, ∀ x ξ,
        ‖mixedDeriv α' β' (fun p ↦ ((L_id ∘ deriv G ∘ g) p).comp (d.coefficient p)) x ξ‖ ≤
          C * (1 + ‖ξ‖ ^ 2) ^ (((0 : ℝ) + ν - β'.length) / 2) := by
    choose C₂ _ hC₂ using isUniform_iff.1 hd
    refine ⟨(β'.sublists'.revzip.map fun t ↦
      (α'.sublists'.revzip.map fun s ↦
        (if s.1.length + t.1.length ≤ k then C₁ s.1 t.1 else 0) * C₂ s.2 t.2).sum).sum,
      fun x ξ ↦ ?_⟩
    have hcomp := norm_mixedDeriv_comp_le
      (L_id.contDiff.comp (hG'.comp_contDiff hg hpos)) d.contDiff_coefficient
      (C := fun s t ↦ if s.length + t.length ≤ k then C₁ s t else ‖mixedDeriv s t
        (L_id ∘ deriv G ∘ g) x ξ‖ * (1 + ‖ξ‖ ^ 2) ^ (-(((0 : ℝ) - t.length) / 2)))
      (D := C₂) (fun s t ↦ by
        split_ifs with h
        · exact hC₁ s t h x ξ
        · rw [mul_assoc, ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero, mul_one])
      (fun s t ↦ hC₂ s t x ξ) α' β'
    refine hcomp.trans_eq (congrArg (· * _) (congrArg List.sum (List.map_congr_left fun t ht ↦
      congrArg List.sum (List.map_congr_left fun s hs ↦ ?_))))
    have hs_len : s.1.length + s.2.length = α'.length := by
      simpa using (List.revzip_sublists' _ _ _ hs).length_eq
    have ht_len : t.1.length + t.2.length = β'.length := by
      simpa using (List.revzip_sublists' _ _ _ ht).length_eq
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  have hbd : ∀ (k : ℕ) {G : ℝ → ℝ}, ContDiffOn ℝ ∞ G (Ioi 0) →
      ∀ α β : List (Fin n), α.length + β.length ≤ k → ∃ C : ℝ, ∀ x ξ,
        ‖mixedDeriv α β (L_id ∘ G ∘ g) x ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (((0 : ℝ) - β.length) / 2) := by
    intro k; induction k with
    | zero =>
      intro G hG α β hlen
      obtain ⟨rfl, rfl⟩ : α = [] ∧ β = [] := by
        simpa [List.length_eq_zero_iff] using Nat.le_zero.1 hlen
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((L_id.contDiff.comp_contDiffOn hG).continuousOn.mono
          fun t (ht : t ∈ Icc δ (Cq0 + δ)) ↦ lt_of_lt_of_le hδ ht.1)
      exact ⟨M, fun x ξ ↦ by simpa using hM (g (x, ξ)) ⟨hlb (x, ξ), hub (x, ξ)⟩⟩
    | succ k ih =>
      intro G hG α β hlen
      rcases Nat.lt_or_eq_of_le hlen with hlt | heq
      · exact ih hG α β (Nat.lt_succ_iff.1 hlt)
      have hG' : ContDiffOn ℝ ∞ (deriv G) (Ioi 0) := hG.deriv_of_isOpen isOpen_Ioi le_rfl
      have hLG : ContDiff ℝ ∞ (L_id ∘ G ∘ g) := L_id.contDiff.comp (hG.comp_contDiff hg hpos)
      choose C₁ hC₁ using fun s t : List (Fin n) ↦
        show ∃ C : ℝ, s.length + t.length ≤ k → ∀ x ξ,
            ‖mixedDeriv s t (L_id ∘ deriv G ∘ g) x ξ‖ ≤
              C * (1 + ‖ξ‖ ^ 2) ^ (((0 : ℝ) - t.length) / 2) from
          if hst : s.length + t.length ≤ k then let ⟨C, hC⟩ := ih hG' s t hst; ⟨C, fun _ ↦ hC⟩
          else ⟨0, fun h ↦ absurd h hst⟩
      rcases List.eq_nil_or_concat' β with rfl | ⟨β', j, rfl⟩
      · rcases List.eq_nil_or_concat' α with rfl | ⟨α', j, rfl⟩
        · simp at heq
        · have hlen' : α'.length + ([] : List (Fin n)).length ≤ k := by
            simp only [List.length_append, List.length_singleton, List.length_nil] at heq ⊢; omega
          obtain ⟨C, hC⟩ := hstep hG' (hq_re.spatialDeriv j) hlen' hC₁
          refine ⟨C, fun x ξ ↦ ?_⟩
          rw [← mixedDeriv_coordinateDeriv_fst hLG, show (fun p : _ × _ ↦
            coordinateDeriv [j] (fun y ↦ (L_id ∘ G ∘ g) (y, p.2)) p.1) =
              fun p ↦ ((L_id ∘ deriv G ∘ g) p).comp ((spatialDeriv j q_re).coefficient p) from
            funext fun ⟨y, η⟩ ↦ by
              dsimp only
              have hch := hchain hG (u := fun z ↦ g (z, η))
                (hg.comp (contDiff_id.prodMk contDiff_const)) (fun z ↦ hpos (z, η)) j y
              have hcd : coordinateDeriv [j] (L_id ∘ fun z ↦ g (z, η)) y =
                  L_id (coordinateDeriv [j] (fun z ↦ g (z, η)) y) :=
                L_id.coordinateDeriv_comp_left [j]
                  ((hg.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)) y
              exact hch.trans (by
                rw [coefficient_spatialDeriv, show (fun y ↦ q_re.coefficient (y, η)) =
                  L_id ∘ fun z ↦ g (z, η) from funext fun _ ↦ coefficient_map _ _ _, hcd]; rfl)]
          simpa only [add_zero] using hC x ξ
      · have hlen' : α.length + β'.length ≤ k := by
          simp only [List.length_append, List.length_singleton] at heq; omega
        obtain ⟨C, hC⟩ := hstep hG' (hq_re.frequencyDeriv j) hlen' hC₁
        refine ⟨C, fun x ξ ↦ ?_⟩
        rw [← mixedDeriv_coordinateDeriv_snd, show (fun p : _ × _ ↦
          coordinateDeriv [j] (fun η ↦ (L_id ∘ G ∘ g) (p.1, η)) p.2) =
            fun p ↦ ((L_id ∘ deriv G ∘ g) p).comp ((frequencyDeriv j q_re).coefficient p) from
          funext fun ⟨y, η⟩ ↦ by
            dsimp only
            have hch := hchain hG (u := fun ζ ↦ g (y, ζ))
              (hg.comp (contDiff_const.prodMk contDiff_id)) (fun ζ ↦ hpos (y, ζ)) j η
            have hcd : coordinateDeriv [j] (L_id ∘ fun ζ ↦ g (y, ζ)) η =
                L_id (coordinateDeriv [j] (fun ζ ↦ g (y, ζ)) η) :=
              L_id.coordinateDeriv_comp_left [j]
                ((hg.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)) η
            exact hch.trans (by
              rw [coefficient_frequencyDeriv, show (fun η ↦ q_re.coefficient (y, η)) =
                L_id ∘ fun ζ ↦ g (y, ζ) from funext fun _ ↦ coefficient_map _ _ _, hcd]; rfl)]
        exact (hC x ξ).trans_eq (congrArg _ (congrArg _ (by
          simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]; ring)))
  exact ⟨⟨L_id ∘ F ∘ g, L_id.contDiff.comp (hF.comp_contDiff hg hpos), fun _ _ α β ↦ by
    obtain ⟨C, hC⟩ := hbd (α.length + β.length) hF α β le_rfl
    exact ⟨max C 0, le_max_right _ _, fun x _ ξ ↦
      (hC x ξ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩⟩, fun _ ↦ rfl⟩

/-- High-frequency order-zero scalar Gårding inequality on `ℝⁿ`. -/
theorem garding_scalar {n : ℕ} (p_inf c₀ R : ℝ) (hR : 0 ≤ R) (s : Symbol n ℂ ℂ 0)
    (hs : s.HasCompactSpatialSupport) (hs_adj : ∀ z, (s.coefficient z).adjoint = s.coefficient z)
    (hp : ∀ x ξ, R ≤ ‖ξ‖ →
      c₀ ≤ ((Symbol.const ((p_inf : ℂ) • ContinuousLinearMap.id ℂ ℂ) + s).coefficient (x, ξ)
        1).re)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, ℂ),
      (c₀ - ε) * ‖u.toLp 2‖ ^ 2 ≤ (∫ x, ⟪quantizeSchwartzValue
        (Symbol.const ((p_inf : ℂ) • ContinuousLinearMap.id ℂ ℂ) + s).coefficient u x,
        u x⟫_ℂ).re + C * ‖SchwartzMap.toBesselPotentialSpaceCLM (-1) 2 u‖ ^ 2 := by
  set p : Symbol n ℂ ℂ 0 := Symbol.const ((p_inf : ℂ) • ContinuousLinearMap.id ℂ ℂ) + s
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let cId : Symbol 0 ℂ ℂ 0 := Symbol.const ((c₀ : ℂ) • ContinuousLinearMap.id ℂ ℂ)
    let r : Symbol 0 ℂ ℂ (-1) := Symbol.ofBoundedFrequencySupport (p - cId).coefficient
      (p - cId).contDiff_coefficient 1 fun _ ξ hξ ↦ by
        rw [Subsingleton.elim ξ 0, norm_zero] at hξ; linarith
    have hr_s : r.HasCompactSpatialSupport := hasCompactSpatialSupport_iff.2
      ⟨{0}, isCompact_singleton, fun x hx _ ↦ False.elim (hx (Subsingleton.elim x 0))⟩
    obtain ⟨C, hC0, hC⟩ := hr_s.isUniform.exists_abs_re_integral_inner_quantizeSchwartzValue_le hε
    refine ⟨C, hC0, fun u ↦ ?_⟩
    have hp_eq : p = cId + Symbol.inclusion (by norm_num) r :=
      Symbol.ext (funext fun _ ↦ by simp [cId, r])
    have hcId_re : (∫ x, ⟪quantizeSchwartzValue cId.coefficient u x, u x⟫_ℂ).re =
        c₀ * ‖u.toLp 2 volume‖ ^ 2 := by
      rw [show ∫ x, ⟪quantizeSchwartzValue cId.coefficient u x, u x⟫_ℂ =
          (c₀ : ℂ) * ⟪u.toLp 2 volume, u.toLp 2 volume⟫_ℂ by
        rw [SchwartzMap.inner_toL2_toL2_eq (μ := volume), ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only [cId]
        rw [← quantizeUniformCLM_apply _ (isUniform_const _), quantizeUniformCLM_const,
          SchwartzMap.postcompCLM_apply, smul_apply, ContinuousLinearMap.id_apply, inner_smul_left,
          Complex.conj_ofReal], re_ofReal_mul_inner_self]
    have hre_p : (∫ x, ⟪quantizeSchwartzValue p.coefficient u x, u x⟫_ℂ).re =
        c₀ * ‖u.toLp 2 volume‖ ^ 2 +
          (∫ x, ⟪quantizeSchwartzValue r.coefficient u x, u x⟫_ℂ).re := by
      rw [hp_eq, integral_inner_quantize_add (isUniform_const _)
        (hr_s.isUniform.inclusion (by norm_num)) u, coefficient_inclusion, Complex.add_re, hcId_re]
    have habs : -((∫ x, ⟪quantizeSchwartzValue r.coefficient u x, u x⟫_ℂ).re) ≤
        ε * ‖u.toLp 2 volume‖ ^ 2 + C * ‖SchwartzMap.toBesselPotentialSpaceCLM (-1) 2 u‖ ^ 2 :=
      (neg_le_abs _).trans (hC u)
    linarith
  · have hp_unif : p.IsUniform := (isUniform_const _).add hs.isUniform
    obtain ⟨K, hK, hKs⟩ := hasCompactSpatialSupport_iff.1 hs
    let e₀ : CoordinateSpace n := EuclideanSpace.single ⟨0, hn⟩ 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    obtain ⟨R_K, hRK⟩ := hK.isBounded.subset_closedBall 0
    let R₀ : ℝ := max R_K 0 + 1
    have hR₀ : 0 < R₀ := by positivity
    have hx₀_notMem : R₀ • e₀ ∉ K := fun hx₀ ↦ by
      have hle := mem_closedBall_zero_iff.1 (hRK hx₀)
      rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg hR₀.le] at hle; linarith [le_max_left R_K 0]
    have hp_inf_ge : c₀ ≤ p_inf := by
      have h := hp (R₀ • e₀) (R • e₀) (by rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg hR])
      simpa only [p, coefficient_add, coefficient_const, Pi.add_apply, smul_apply,
        ContinuousLinearMap.id_apply, hKs _ hx₀_notMem _, add_zero, smul_eq_mul, mul_one,
        Complex.ofReal_re] using h
    let b_x : ContDiffBump (0 : CoordinateSpace n) := ⟨R₀, R₀ + 1, hR₀, by linarith⟩
    let b_ξ : ContDiffBump (0 : CoordinateSpace n) := ⟨R + 1, R + 2, by positivity, by linarith⟩
    let L_eval : (ℂ →L[ℂ] ℂ) →L[ℝ] ℝ :=
      Complex.reCLM.comp ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).restrictScalars ℝ)
    let p_re : CoordinateSpace n × CoordinateSpace n → ℝ := L_eval ∘ p.coefficient
    obtain ⟨M₀, hM₀⟩ := (hK.prod (isCompact_closedBall (0 : CoordinateSpace n) (R + 1)))
      |>.exists_bound_of_continuousOn ((continuous_const (y := c₀)).sub
        (L_eval.contDiff.comp p.contDiff_coefficient).continuous).continuousOn
    let M : ℝ := max M₀ 0
    let liftSym1 : Symbol n ℂ ℂ (-1) := bumpScalarSymbol (-1) M b_x b_ξ
    have hlift_supp : liftSym1.HasCompactSpatialSupport :=
      hasCompactSpatialSupport_bumpScalarSymbol (-1) M b_x b_ξ
    let qSym : Symbol n ℂ ℂ 0 := p + Symbol.inclusion (by norm_num) liftSym1
    have hq_unif : qSym.IsUniform := hp_unif.add (hlift_supp.isUniform.inclusion (by norm_num))
    let δ : ℝ := ε / 3
    have hδ : 0 < δ := by positivity
    let c₁ : ℝ := c₀ - ε / 3
    let qShift : Symbol n ℂ ℂ 0 :=
      qSym + Symbol.const (((-c₁ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ)
    have hqShift_lb : ∀ z, δ ≤ (qShift.coefficient z 1).re := fun ⟨x, ξ⟩ ↦ by
      have hq_val : (qShift.coefficient (x, ξ) 1).re = p_re (x, ξ) + M * b_x x * b_ξ ξ - c₁ := by
        simp [qShift, qSym, liftSym1, coefficient_bumpScalarSymbol, p_re, L_eval, sub_eq_add_neg]
      have hterm0 : 0 ≤ M * b_x x * b_ξ ξ :=
        mul_nonneg (mul_nonneg (le_max_right _ _) b_x.nonneg) b_ξ.nonneg
      dsimp only [c₁, δ] at hq_val ⊢; rw [hq_val]
      by_cases hx : x ∈ K
      · rcases le_or_gt (R + 1) ‖ξ‖ with hξ | hξ
        · have hp_ge : c₀ ≤ p_re (x, ξ) := hp x ξ (by linarith); linarith
        · have hbx1 : b_x x = 1 := b_x.one_of_mem_closedBall (mem_closedBall_zero_iff.2
            ((mem_closedBall_zero_iff.1 (hRK hx)).trans (by linarith [le_max_left R_K 0])))
          have hM_le : c₀ - p_re (x, ξ) ≤ M := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le
            |>.trans ((hM₀ (x, ξ) ⟨hx, mem_closedBall_zero_iff.2 hξ.le⟩).trans (le_max_left _ _)))
          rw [hbx1, b_ξ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hξ.le), mul_one, mul_one]
          linarith
      · have hp_out : p_re (x, ξ) = p_inf := by simp [p_re, L_eval, p, hKs x hx ξ]
        rw [hp_out]; linarith
    obtain ⟨bSym, hbSym⟩ := exists_postcomp_symbol (q := qShift) (hq_unif.add (isUniform_const _))
      hδ hqShift_lb (F := Real.sqrt) (contDiffOn_id.sqrt fun _ ht ↦ ne_of_gt ht)
    let b_inf : ℝ := √(p_inf - c₁)
    let s_b : Symbol n ℂ ℂ 0 := bSym - Symbol.const ((b_inf : ℂ) • ContinuousLinearMap.id ℂ ℂ)
    have hsb_supp : s_b.HasCompactSpatialSupport := hasCompactSpatialSupport_iff.2
      ⟨K ∪ closedBall 0 (R₀ + 1), hK.union (isCompact_closedBall _ _), fun x hx ξ ↦ by
        rw [Set.mem_union, not_or] at hx
        have hbx0 : b_x x = 0 := b_x.zero_of_le_dist (by
          have h := hx.2; rw [mem_closedBall_zero_iff, not_le] at h; simpa using h.le)
        simp [s_b, hbSym, qShift, qSym, p, liftSym1, coefficient_bumpScalarSymbol,
          hKs x hx.1 ξ, hbx0, b_inf, sub_eq_add_neg]⟩
    let B_inf_fam : Unit → ℂ →L[ℂ] ℂ := fun _ ↦ (b_inf : ℂ) • ContinuousLinearMap.id ℂ ℂ
    let S_fam : Unit → Symbol n ℂ ℂ 0 := fun _ ↦ s_b
    have hS_fam : ∀ k, (S_fam k).HasCompactSpatialSupport := fun _ ↦ hsb_supp
    let B_fam := fun k ↦ Symbol.const (B_inf_fam k) + S_fam k
    let P_gram : Symbol n ℂ ℂ 0 :=
      Symbol.const ((c₁ : ℂ) • ContinuousLinearMap.id ℂ ℂ) +
        ∑ k : Unit, Symbol.inclusion (zero_add (0 : ℝ)).le
          (((B_fam k).map ContinuousLinearMap.adjointRealCLM).comp (B_fam k))
    have hq_eq_P : qSym = P_gram := by
      ext1; funext z
      have hq_sa : (qSym.coefficient z).adjoint = qSym.coefficient z := by
        dsimp only [qSym, p, liftSym1]
        rw [coefficient_add, Pi.add_apply, map_add, coefficient_inclusion, coefficient_add,
          Pi.add_apply, map_add, coefficient_const, adjoint_ofReal_smul_id, hs_adj z,
          coefficient_bumpScalarSymbol, adjoint_ofReal_smul_id]
      have hq_id : qSym.coefficient z =
          (((qSym.coefficient z 1).re : ℂ) • ContinuousLinearMap.id ℂ ℂ) := by
        apply ContinuousLinearMap.ext; intro w
        have h : ⟪qSym.coefficient z 1, (1 : ℂ)⟫_ℂ = ⟪(1 : ℂ), qSym.coefficient z 1⟫_ℂ := by
          conv_rhs => rw [← hq_sa, ContinuousLinearMap.adjoint_inner_right]
        simp only [RCLike.inner_apply, map_one, one_mul, mul_one] at h
        have him : (qSym.coefficient z 1 : ℂ) = ((qSym.coefficient z 1).re : ℂ) :=
          Complex.ext rfl (by simpa using Complex.conj_eq_iff_im.mp h)
        have hw : qSym.coefficient z w = w • qSym.coefficient z 1 := by
          simpa using (qSym.coefficient z).map_smul w (1 : ℂ)
        rw [smul_apply, ContinuousLinearMap.id_apply, hw, smul_eq_mul, smul_eq_mul, ← him, mul_comm]
      have hB_z : (B_fam ()).coefficient z =
          (((√(qShift.coefficient z 1).re : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ) := by
        rw [show B_fam () = bSym by dsimp only [B_fam, B_inf_fam, S_fam, s_b]; abel, hbSym z]
      have hB_adj : ((B_fam ()).coefficient z).adjoint = (B_fam ()).coefficient z := by
        rw [hB_z, adjoint_ofReal_smul_id]
      have hsq : √(qShift.coefficient z 1).re * √(qShift.coefficient z 1).re =
          (qSym.coefficient z 1).re - c₁ := by
        rw [Real.mul_self_sqrt (hδ.le.trans (hqShift_lb z))]; simp [qShift, sub_eq_add_neg]
      rw [hq_id]; dsimp only [P_gram]; rw [Finset.univ_unique, Finset.sum_singleton]
      simp only [coefficient_add, coefficient_const, coefficient_inclusion, coefficient_comp,
        coefficient_map, ContinuousLinearMap.adjointRealCLM_apply, Pi.add_apply]
      rw [show default = () from rfl, hB_adj, hB_z, ContinuousLinearMap.smul_comp,
        ContinuousLinearMap.comp_smul, ContinuousLinearMap.id_comp, smul_smul, ← add_smul]
      congr 1; rw [← Complex.ofReal_mul, hsq, ← Complex.ofReal_add]; push_cast; ring
    obtain ⟨C₁, hC₁0, hC₁⟩ := garding_gram_sum B_inf_fam S_fam hS_fam c₁ hδ
    obtain ⟨C₂, hC₂0, hC₂⟩ :=
      hlift_supp.isUniform.exists_abs_re_integral_inner_quantizeSchwartzValue_le hδ
    refine ⟨C₁ + C₂, add_nonneg hC₁0 hC₂0, fun u ↦ ?_⟩
    have h1 : (c₁ - δ) * ‖u.toLp 2 volume‖ ^ 2 ≤
        (∫ x, ⟪quantizeSchwartzValue P_gram.coefficient u x, u x⟫_ℂ).re +
          C₁ * ‖SchwartzMap.toBesselPotentialSpaceCLM (-1) 2 u‖ ^ 2 := hC₁ u
    have h2 : (∫ x, ⟪quantizeSchwartzValue liftSym1.coefficient u x, u x⟫_ℂ).re ≤
        δ * ‖u.toLp 2 volume‖ ^ 2 + C₂ * ‖SchwartzMap.toBesselPotentialSpaceCLM (-1) 2 u‖ ^ 2 :=
      (le_abs_self _).trans (hC₂ u)
    rw [← hq_eq_P,
      integral_inner_quantize_add hp_unif (hlift_supp.isUniform.inclusion (by norm_num)) u,
      coefficient_inclusion, Complex.add_re, show c₁ - δ = c₀ - ε / 3 - ε / 3 from rfl] at h1
    rw [show δ = ε / 3 from rfl] at h2; linarith

/-- Sharpness of asymptotic spatial positivity in positive dimension: if `0 < n`, `s` has compact
spatial support, and `p_∞ < c₀ - ε`, then the Gårding inequality fails at level `c₀ - ε`. -/
theorem not_exists_garding_scalar_of_lt {n : ℕ} (hn : 0 < n) {p_inf c₀ ε : ℝ}
    {s : Symbol n ℂ ℂ 0} (hs : s.HasCompactSpatialSupport) (hlt : p_inf < c₀ - ε) :
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, ℂ),
      (c₀ - ε) * ‖u.toLp 2‖ ^ 2 ≤ (∫ x, ⟪quantizeSchwartzValue
        (Symbol.const ((p_inf : ℂ) • ContinuousLinearMap.id ℂ ℂ) + s).coefficient u x,
        u x⟫_ℂ).re + C * ‖SchwartzMap.toBesselPotentialSpaceCLM (-1) 2 u‖ ^ 2 := by
  set p : Symbol n ℂ ℂ 0 := Symbol.const ((p_inf : ℂ) • ContinuousLinearMap.id ℂ ℂ) + s
  rintro ⟨C, hC0, hC⟩
  obtain ⟨K, hK, hKs⟩ := hasCompactSpatialSupport_iff.1 hs
  obtain ⟨R_K, hRK⟩ := hK.isBounded.subset_closedBall 0
  let e₀ : CoordinateSpace n := EuclideanSpace.single ⟨0, hn⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let x₀ : CoordinateSpace n := (max R_K 0 + 2) • e₀
  let b : ContDiffBump x₀ := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let φ : 𝓢(CoordinateSpace n, ℂ) :=
    (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have hφ_apply : ∀ x, φ x = (b x : ℂ) := fun x ↦ HasCompactSupport.toSchwartzMap_toFun _ _ x
  have hφ_ne_zero : φ ≠ 0 := fun h0 ↦ by
    have hval : φ x₀ = 0 := by simp [h0]
    rw [hφ_apply, Complex.ofReal_eq_zero] at hval
    linarith [b.one_of_mem_closedBall (mem_closedBall_self (by norm_num))]
  have hφ_norm_pos : 0 < ‖φ.toLp 2 volume‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr fun h0 ↦ hφ_ne_zero (SchwartzMap.injective_toLp 2 volume
      (h0.trans (map_zero (SchwartzMap.toLpCLM ℂ ℂ 2 volume)).symm))) 2
  let u : CoordinateSpace n → 𝓢(CoordinateSpace n, ℂ) :=
    fun ξ ↦ φ.cutoffExponential 1 ((2 * π) • ξ) 1
  have hu_apply : ∀ ξ x, u ξ x = Complex.exp (⟪x, (2 * π) • ξ⟫ * Complex.I) * φ x := fun ξ x ↦ by
    rw [SchwartzMap.cutoffExponential_apply φ one_ne_zero ((2 * π) • ξ) (1 : ℂ) x]; simp
  have hu_L2 : ∀ ξ, ‖(u ξ).toLp 2 volume‖ ^ 2 = ‖φ.toLp 2 volume‖ ^ 2 := fun ξ ↦ by
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [(u ξ).coeFn_toLp 2 volume, φ.coeFn_toLp 2 volume] with x h₁ h₂
    rw [h₁, h₂, hu_apply, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hu_quad : ∀ ξ, (∫ x, ⟪quantizeSchwartzValue p.coefficient (u ξ) x, u ξ x⟫_ℂ).re =
      p_inf * ‖φ.toLp 2 volume‖ ^ 2 := fun ξ ↦ by
    have hpoint : ∀ x, ⟪quantizeSchwartzValue p.coefficient (u ξ) x, u ξ x⟫_ℂ =
        (p_inf : ℂ) * ⟪u ξ x, u ξ x⟫_ℂ := fun x ↦ by
      by_cases hxK : x ∈ K
      · have hdist : 1 ≤ dist x x₀ := by
          have hx_le := mem_closedBall_zero_iff.1 (hRK hxK)
          have hx₀_eq : ‖x₀‖ = max R_K 0 + 2 := by
            rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg (by positivity)]
          rw [dist_comm, dist_eq_norm]; linarith [norm_sub_norm_le x₀ x, le_max_left R_K 0]
        simp [hu_apply, hφ_apply, b.zero_of_le_dist hdist]
      · rw [quantizeSchwartzValue_congr_left (fun η ↦ by
            simp [p, hKs x hxK η] : ∀ η, p.coefficient (x, η) =
              (Symbol.const ((p_inf : ℂ) • ContinuousLinearMap.id ℂ ℂ)).coefficient (x, η)),
          ← quantizeUniformCLM_apply _ (isUniform_const _), quantizeUniformCLM_const,
          SchwartzMap.postcompCLM_apply, smul_apply, ContinuousLinearMap.id_apply,
          inner_smul_left, Complex.conj_ofReal]
    rw [show ∫ x, ⟪quantizeSchwartzValue p.coefficient (u ξ) x, u ξ x⟫_ℂ =
        (p_inf : ℂ) * ⟪(u ξ).toLp 2 volume, (u ξ).toLp 2 volume⟫_ℂ by
      rw [SchwartzMap.inner_toL2_toL2_eq (μ := volume), ← integral_const_mul]
      exact integral_congr_ae (.of_forall hpoint), re_ofReal_mul_inner_self, hu_L2]
  have hu_fourier : ∀ ξ ζ, 𝓕 (u ξ) ζ = 𝓕 φ (ζ - ξ) := fun ξ ζ ↦ by
    have hf := SchwartzMap.fourier_cutoffExponential φ one_ne_zero ((2 * π) • ξ) (1 : ℂ) ζ
    rw [inv_smul_smul₀ Real.two_pi_pos.ne'] at hf; simpa [u] using hf
  have hu_Hminus1 : ∀ ξ, ‖SchwartzMap.toBesselPotentialSpaceCLM (-1) 2 (u ξ)‖ ^ 2 ≤
      2 * (∫ η, (1 + ‖η‖ ^ 2) * ‖𝓕 φ η‖ ^ 2) * (1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ) := fun ξ ↦ by
    have hm := SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier (-1) (u ξ) 2
    rw [SchwartzMap.norm_toBesselPotentialSpaceCLM, ← Lp.norm_toLp _ hm, MemLp.norm_toLp_sq]
    have hbase : Integrable fun η : CoordinateSpace n ↦ (1 + ‖η‖ ^ 2) * ‖𝓕 φ η‖ ^ 2 :=
      ((((𝓕 φ).memLp 2 volume).integrable_norm_pow two_ne_zero).add
        ((𝓕 φ).integrable_norm_pow_mul_norm_sq (μ := volume) 2)).congr
          (.of_forall fun η ↦ by rw [Pi.add_apply]; ring)
    have hint_dom : Integrable fun ζ : CoordinateSpace n ↦
        2 * (1 + ‖ζ - ξ‖ ^ 2) * ‖𝓕 φ (ζ - ξ)‖ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ) :=
      ((hbase.comp_sub_right ξ).const_mul (2 : ℝ) |>.mul_const
        ((1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ))).congr (.of_forall fun _ ↦ by dsimp only; ring)
    refine (integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) hint_dom
      (.of_forall fun ζ ↦ ?_)).trans_eq ?_
    · rw [hu_fourier, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
      have hpeetre := one_add_norm_sq_rpow_le_mul_sub (-1 : ℝ) ζ ξ
      simp only [abs_neg, abs_one] at hpeetre
      have hsq_peetre := pow_le_pow_left₀ (by positivity) hpeetre 2
      have h2 : (2 ^ ((1 : ℝ) / 2)) ^ 2 = (2 : ℝ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul two_pos.le]; norm_num
      have ha : ((1 + ‖ζ - ξ‖ ^ 2) ^ ((1 : ℝ) / 2)) ^ 2 = 1 + ‖ζ - ξ‖ ^ 2 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
      have hb' : ((1 + ‖ξ‖ ^ 2) ^ ((-1 : ℝ) / 2)) ^ 2 = (1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
      calc ((1 + ‖ζ‖ ^ 2) ^ ((-1 : ℝ) / 2)) ^ 2 * ‖𝓕 φ (ζ - ξ)‖ ^ 2
          ≤ (2 * (1 + ‖ζ - ξ‖ ^ 2) * (1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ)) * ‖𝓕 φ (ζ - ξ)‖ ^ 2 := by
            gcongr; exact hsq_peetre.trans_eq (by rw [mul_pow, mul_pow, h2, ha, hb'])
        _ = 2 * (1 + ‖ζ - ξ‖ ^ 2) * ‖𝓕 φ (ζ - ξ)‖ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ) := by ring
    · rw [integral_sub_right_eq_self
        (fun η ↦ 2 * (1 + ‖η‖ ^ 2) * ‖𝓕 φ η‖ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ)) ξ,
        integral_mul_const]; simp only [← integral_const_mul, mul_assoc]
  let I_φ : ℝ := ∫ η, (1 + ‖η‖ ^ 2) * ‖𝓕 φ η‖ ^ 2
  have hI_nonneg : 0 ≤ I_φ := integral_nonneg fun _ ↦ by positivity
  let gap : ℝ := (c₀ - ε - p_inf) * ‖φ.toLp 2 volume‖ ^ 2
  have hgap_pos : 0 < gap := mul_pos (by linarith) hφ_norm_pos
  let ξ_bad : CoordinateSpace n := √(max 0 ((2 * C * I_φ + 1) / gap)) • e₀
  have hξ_bad_sq : ‖ξ_bad‖ ^ 2 = max 0 ((2 * C * I_φ + 1) / gap) := by
    rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (le_max_left _ _)]
  have hbad : (c₀ - ε) * ‖(u ξ_bad).toLp 2 volume‖ ^ 2 ≤
      (∫ x, ⟪quantizeSchwartzValue p.coefficient (u ξ_bad) x, u ξ_bad x⟫_ℂ).re +
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM (-1) 2 (u ξ_bad)‖ ^ 2 := hC (u ξ_bad)
  rw [hu_L2, hu_quad] at hbad
  have hH := mul_le_mul_of_nonneg_left (hu_Hminus1 ξ_bad) hC0
  have hsmall : C * (2 * I_φ * (1 + ‖ξ_bad‖ ^ 2) ^ (-1 : ℝ)) < gap := by
    rw [hξ_bad_sq, Real.rpow_neg_one, ← mul_assoc, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
    nlinarith [(div_le_iff₀ hgap_pos).1 (le_max_right 0 ((2 * C * I_φ + 1) / gap))]
  dsimp only [gap] at hsmall; linarith

end ScalarGarding

end PaperLib.Analysis.Pseudodifferential
