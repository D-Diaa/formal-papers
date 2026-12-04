/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.BumpingCalculus
public import PaperLib.Analysis.SeveralComplexVariablesDbar.NormalForm
import PaperLib.Analysis.SeveralComplexVariablesDbar.BumpingInduction
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import TauCeti.Analysis.Analytic.Complexification.Basic
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Complex.LeviForm

/-!
# Segre Variety Persistence and Non-Existence of Complex Curves (Diederich–Fornæss Theorem 2)

This module proves the local non-existence of nonconstant holomorphic curves inside real-analytic
finite-type pseudoconvex boundaries (`NoHoloCurveOn`) and its persistence under outward bumping:

1. **Persistence under bumping** (`noHoloCurveOn_of_bump_dim0`, `noHoloCurveOn_of_bump_dim1`):
   if `φ` admits no nonconstant holomorphic curve in `{graphDefFn φ = 0} ∩ ball 0 ρ₀` and `φ₁`
   coincides with `φ` on its Levi-degeneracy locus (`leviScalar φ₁ = 0` for `m = 0`,
   `leviDet φ₁ = 0` for `m = 1` with PSD reduced Levi form), then `φ₁` admits no nonconstant
   holomorphic curve in `{graphDefFn φ₁ = 0} ∩ ball 0 (min (ρ₁ / 2) ρ₀)`.
2. **Complexification and Segre varieties** (`exists_segre_graph`,
   `segre_invariant_along_holoCurve`): the real-analytic defining function `graphDefFn G.φ`
   polarizes to a Hermitian-symmetric holomorphic function `R (z, w)` with implicit Segre graph
   `z₀ = h (z', w)`, and any holomorphic curve `γ ⊂ {graphDefFn G.φ = 0}` satisfies
   `R (γ t, conjVec (γ s)) = 0` identically.
3. **Diederich–Fornæss Theorem 2 in `ℂ²`** (`noHoloCurveOn_of_graphNormalForm_dim0`): finite
   D'Angelo `1`-type at `0` implies `∃ ρ > 0, NoHoloCurveOn ρ G.φ`.
-/

@[expose] public section

open Complex Filter Function Metric Polynomial Real Set Topology
open scoped ComplexConjugate

namespace Complex

section SegreVarietySec

/-! ### Predicate `NoHoloCurveOn` and Persistence Under Outward Bumping -/

/-- No nonconstant holomorphic curve lies inside `{graphDefFn φ = 0} ∩ ball 0 ρ`. -/
def NoHoloCurveOn {m : ℕ} (ρ : ℝ) (φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ) : Prop :=
  ∀ (ε : ℝ) (γ : ℂ → EuclideanSpace ℂ (Fin (m + 2))),
    0 < ε → AnalyticOnNhd ℂ γ (ball 0 ε) →
    (∀ t ∈ ball (0 : ℂ) ε, γ t ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ ∧
      graphDefFn φ (γ t) = 0) →
    ∀ t ∈ ball (0 : ℂ) ε, γ t = γ 0

/-- Monotonicity of `NoHoloCurveOn` under shrinking the radius `ρ`. -/
theorem noHoloCurveOn_mono {m : ℕ} {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂)
    {φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ} (hno : NoHoloCurveOn ρ₂ φ) :
    NoHoloCurveOn ρ₁ φ :=
  fun ε γ hε hγ hmem ↦ hno ε γ hε hγ fun t ht ↦
    ⟨ball_subset_ball h (hmem t ht).1, (hmem t ht).2⟩

/-- Along any holomorphic curve in `{graphDefFn φ₁ = 0} ∩ ball 0 (ρ₁ / 2)`, the velocity `deriv γ t`
is a complex tangent vector lying in the null cone of the reduced Levi form `redLevi φ₁`. -/
private lemma redLevi_eq_zero_along_holoCurve {m : ℕ} {ρ₁ ε : ℝ}
    {φ₁ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hφ₁ : AnalyticOnNhd ℝ φ₁ (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ₁))
    {γ : ℂ → EuclideanSpace ℂ (Fin (m + 2))} (hγ_an : AnalyticOnNhd ℂ γ (ball 0 ε))
    (hγ_mem : ∀ t ∈ ball (0 : ℂ) ε,
      γ t ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) (ρ₁ / 2) ∧ graphDefFn φ₁ (γ t) = 0) :
    ∀ t ∈ ball (0 : ℂ) ε,
      deriv γ t = tangLift φ₁ (imTailCLM m (γ t)) (euclideanTail (deriv γ t)) ∧
      (redLevi φ₁ (imTailCLM m (γ t)) (euclideanTail (deriv γ t))
        (euclideanTail (deriv γ t))).re = 0 := by
  intro t ht
  have hρ₁ : 0 < ρ₁ := by
    have hlt := mem_ball_zero_iff.mp (hγ_mem t ht).1
    linarith [norm_nonneg (γ t)]
  have hw_half : γ t ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) (ρ₁ / 2) := (hγ_mem t ht).1
  have hw_ρ : γ t ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ₁ :=
    ball_subset_ball (by linarith) hw_half
  have hq : imTailCLM m (γ t) ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) (ρ₁ / 2) := by
    simpa only [imTailCLM_apply] using imTail_mem_ball hw_half
  have hr_an : AnalyticAt ℝ (graphDefFn φ₁) (γ t) := analyticOnNhd_graphDefFn hφ₁ _ hw_ρ
  have hcomp_ev : (graphDefFn φ₁ ∘ γ) =ᶠ[𝓝 t] (fun _ : ℂ ↦ (0 : ℝ)) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds ht) fun s hs ↦ (hγ_mem s hs).2
  have hfd_comp : fderiv ℝ (graphDefFn φ₁ ∘ γ) t = 0 := by
    rw [hcomp_ev.fderiv_eq]; simp
  have hγ_c : DifferentiableAt ℂ γ t := (hγ_an t ht).differentiableAt
  have hγ_r : DifferentiableAt ℝ γ t := hγ_c.restrictScalars ℝ
  have hγ_fd (u : ℂ) : fderiv ℝ γ t u = u • deriv γ t := by
    have h1 : fderiv ℝ γ t u = fderiv ℂ γ t u := by
      rw [hγ_c.fderiv_restrictScalars ℝ]; rfl
    rw [h1, hγ_c.hasDerivAt.hasFDerivAt.fderiv]
    simp
  have hchain (u : ℂ) : fderiv ℝ (graphDefFn φ₁) (γ t) (u • deriv γ t) = 0 := by
    have h := fderiv_comp t hr_an.differentiableAt hγ_r
    have hu := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L u) h
    rw [hfd_comp] at hu
    simpa only [ContinuousLinearMap.comp_apply, hγ_fd, zero_apply] using hu.symm
  have hcd : cdiff (graphDefFn φ₁) (γ t) (deriv γ t) = 0 := by
    rw [cdiff_apply]
    have h1 := hchain 1
    have hI := hchain I
    rw [one_smul] at h1
    simp [h1, hI]
  have hlift := eq_tangLift_of_cdiff_eq_zero hφ₁ hq hcd
  refine ⟨hlift, ?_⟩
  have hcomp_fd2 : fderiv ℝ (fderiv ℝ (graphDefFn φ₁ ∘ γ)) t = 0 := by
    have hev_fd : fderiv ℝ (graphDefFn φ₁ ∘ γ) =ᶠ[𝓝 t] 0 := by
      filter_upwards [isOpen_ball.mem_nhds ht] with s hs
      have hloc : (graphDefFn φ₁ ∘ γ) =ᶠ[𝓝 s] (fun _ : ℂ ↦ (0 : ℝ)) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hs) fun u hu ↦ (hγ_mem u hu).2
      rw [hloc.fderiv_eq]; simp
    rw [hev_fd.fderiv_eq]; simp
  have hlevi_zero : (TauCeti.leviForm (graphDefFn φ₁ ∘ γ) t 1 1).re = 0 := by
    simp [TauCeti.re_leviForm_apply, hcomp_fd2]
  have hpull := TauCeti.leviForm_comp_apply (f := graphDefFn φ₁) (g := γ) (b := t)
    (hr_an.contDiffAt.of_le le_top) ((hγ_an t ht).contDiffAt.of_le le_top) 1 1
  have hfd_c1 : fderiv ℂ γ t 1 = deriv γ t := by
    rw [hγ_c.hasDerivAt.hasFDerivAt.fderiv]; simp
  rw [hfd_c1, leviForm_graphDefFn_eq_redLevi hφ₁ hq hcd] at hpull
  rw [← hpull]
  exact hlevi_zero

/-- Common helper: if a holomorphic curve `γ` in `{graphDefFn φ₁ = 0} ∩ ball 0 (min (ρ₁/2) ρ₀)`
has nonconstant velocity and every nonzero-velocity point satisfies `φ₁ = φ`, then `NoHoloCurveOn`
for `φ` yields a contradiction. -/
private lemma noHoloCurveOn_of_bump_core {m : ℕ} {ρ₀ ρ₁ : ℝ}
    {φ φ₁ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hno : NoHoloCurveOn ρ₀ φ)
    (hagree : ∀ (ε : ℝ) (γ : ℂ → EuclideanSpace ℂ (Fin (m + 2))),
      0 < ε → AnalyticOnNhd ℂ γ (ball 0 ε) →
      (∀ t ∈ ball (0 : ℂ) ε, γ t ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) (min (ρ₁ / 2) ρ₀) ∧
        graphDefFn φ₁ (γ t) = 0) →
      ∀ t ∈ ball (0 : ℂ) ε, deriv γ t ≠ 0 →
        φ₁ (imTailCLM m (γ t)) = φ (imTailCLM m (γ t))) :
    NoHoloCurveOn (min (ρ₁ / 2) ρ₀) φ₁ := by
  intro ε γ hε hγ_an hγ_mem
  by_contra hnc
  push Not at hnc
  obtain ⟨t₀, ht₀, hne₀⟩ := hnc
  -- Find `t₁ ∈ ball 0 ε` with `deriv γ t₁ ≠ 0`.
  have hder_nz : ∃ t₁ ∈ ball (0 : ℂ) ε, deriv γ t₁ ≠ 0 := by
    by_contra hall0
    push Not at hall0
    have hconst := (convex_ball (0 : ℂ) ε).is_const_of_fderivWithin_eq_zero
      hγ_an.differentiableOn (fun t ht ↦ by
        rw [fderivWithin_eq_fderiv (isOpen_ball.uniqueDiffWithinAt ht)
          (hγ_an t ht).differentiableAt,
          (hγ_an t ht).differentiableAt.hasDerivAt.hasFDerivAt.fderiv, hall0 t ht]
        simp) ht₀ (mem_ball_self hε)
    exact hne₀ hconst
  obtain ⟨t₁, ht₁, hder₁⟩ := hder_nz
  have hder_cont : ContinuousAt (deriv γ) t₁ := (hγ_an.deriv t₁ ht₁).continuousAt
  obtain ⟨η, hη, hη_sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (isOpen_ball.mem_nhds ht₁) (hder_cont.eventually_ne hder₁))
  let σ : ℂ → EuclideanSpace ℂ (Fin (m + 2)) := fun u ↦ γ (t₁ + u)
  have hσ_an : AnalyticOnNhd ℂ σ (ball 0 η) := fun u hu ↦
    AnalyticAt.comp (g := γ) (f := fun s ↦ t₁ + s)
      (hγ_an (t₁ + u) (hη_sub (by simpa [mem_ball, dist_eq_norm] using hu)).1)
      (analyticAt_const.add analyticAt_id)
  have hσ_mem : ∀ u ∈ ball (0 : ℂ) η,
      σ u ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ₀ ∧ graphDefFn φ (σ u) = 0 := by
    intro u hu
    have hu_b : t₁ + u ∈ ball t₁ η := by simpa [mem_ball, dist_eq_norm] using hu
    have htu_mem := (hη_sub hu_b).1
    have htu_der := (hη_sub hu_b).2
    have hm := hγ_mem (t₁ + u) htu_mem
    refine ⟨ball_subset_ball (min_le_right _ _) hm.1, ?_⟩
    have heq := hagree ε γ hε hγ_an hγ_mem (t₁ + u) htu_mem htu_der
    have h0 := hm.2
    simp only [graphDefFn_apply, imTailCLM_apply] at h0 heq ⊢
    linarith
  have hσ_const := hno η σ hη hσ_an hσ_mem
  have hder_σ0 : deriv σ 0 = 0 := by
    have hev : σ =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ σ 0 :=
      Filter.eventually_of_mem (ball_mem_nhds 0 hη) hσ_const
    rw [hev.deriv_eq]; simp
  have hder_eq : deriv σ 0 = deriv γ t₁ := by
    have h1 : HasDerivAt σ (deriv γ t₁) 0 := by
      have hadd : HasDerivAt (fun u : ℂ ↦ t₁ + u) 1 0 := (hasDerivAt_id (0 : ℂ)).const_add t₁
      have hγ' : HasDerivAt γ (deriv γ t₁) (t₁ + 0) := by
        simpa only [add_zero] using (hγ_an t₁ ht₁).differentiableAt.hasDerivAt
      have hc : HasDerivAt σ ((1 : ℂ) • deriv γ t₁) 0 := hγ'.scomp (0 : ℂ) hadd
      rwa [one_smul] at hc
    exact h1.deriv
  exact hder₁ (hder_eq.symm.trans hder_σ0)

/-- **Persistence of `NoHoloCurveOn` under outward bumping in `ℂ²` (`m = 0`).** -/
theorem noHoloCurveOn_of_bump_dim0 {ρ₀ ρ₁ : ℝ}
    {φ φ₁ : ℝ × EuclideanSpace ℂ (Fin 1) → ℝ}
    (hno : NoHoloCurveOn ρ₀ φ)
    (hφ₁ : AnalyticOnNhd ℝ φ₁ (ball (0 : ℝ × EuclideanSpace ℂ (Fin 1)) ρ₁))
    (hinv : ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 1)) (ρ₁ / 2),
      leviScalar φ₁ q = 0 → leviScalar φ q = 0 ∧ φ₁ q = φ q) :
    NoHoloCurveOn (min (ρ₁ / 2) ρ₀) φ₁ := by
  refine noHoloCurveOn_of_bump_core hno fun ε γ _ hγ_an hγ_mem t ht hder ↦ ?_
  have hγ_half : ∀ s ∈ ball (0 : ℂ) ε,
      γ s ∈ ball (0 : EuclideanSpace ℂ (Fin 2)) (ρ₁ / 2) ∧ graphDefFn φ₁ (γ s) = 0 :=
    fun s hs ↦ ⟨ball_subset_ball (min_le_left _ _) (hγ_mem s hs).1, (hγ_mem s hs).2⟩
  obtain ⟨hlift, hlevi0⟩ := redLevi_eq_zero_along_holoCurve hφ₁ hγ_an hγ_half t ht
  have hq : imTailCLM 0 (γ t) ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 1)) (ρ₁ / 2) := by
    simpa only [imTailCLM_apply] using imTail_mem_ball (hγ_half t ht).1
  have hv_ne : euclideanTail (deriv γ t) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hlift
    exact hder hlift
  have hv0_ne : (euclideanTail (deriv γ t)).ofLp 0 ≠ 0 := fun h0 ↦
    hv_ne (by ext i; fin_cases i; exact h0)
  rw [re_redLevi_dim0_eq hφ₁ hq] at hlevi0
  have hsc0 : leviScalar φ₁ (imTailCLM 0 (γ t)) = 0 :=
    (mul_eq_zero.mp hlevi0).resolve_left (Complex.normSq_pos.mpr hv0_ne).ne'
  exact (hinv _ hq hsc0).2

/-- **Persistence of `NoHoloCurveOn` under outward bumping in `ℂ³` (`m = 1`).** -/
theorem noHoloCurveOn_of_bump_dim1 {ρ₀ ρ₁ : ℝ}
    {φ φ₁ : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ}
    (hno : NoHoloCurveOn ρ₀ φ)
    (hφ₁ : AnalyticOnNhd ℝ φ₁ (ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ρ₁))
    (hφ₁_levi : ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ₁ / 2),
      ∀ v' : EuclideanSpace ℂ (Fin 2), 0 ≤ (redLevi φ₁ q v' v').re)
    (hinv : ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ₁ / 2),
      leviDet φ₁ q = 0 → leviDet φ q = 0 ∧ φ₁ q = φ q) :
    NoHoloCurveOn (min (ρ₁ / 2) ρ₀) φ₁ := by
  refine noHoloCurveOn_of_bump_core hno fun ε γ _ hγ_an hγ_mem t ht hder ↦ ?_
  have hγ_half : ∀ s ∈ ball (0 : ℂ) ε,
      γ s ∈ ball (0 : EuclideanSpace ℂ (Fin 3)) (ρ₁ / 2) ∧ graphDefFn φ₁ (γ s) = 0 :=
    fun s hs ↦ ⟨ball_subset_ball (min_le_left _ _) (hγ_mem s hs).1, (hγ_mem s hs).2⟩
  obtain ⟨hlift, hlevi0⟩ := redLevi_eq_zero_along_holoCurve hφ₁ hγ_an hγ_half t ht
  have hq : imTailCLM 1 (γ t) ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ₁ / 2) := by
    simpa only [imTailCLM_apply] using imTail_mem_ball (hγ_half t ht).1
  have hv_ne : euclideanTail (deriv γ t) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hlift
    exact hder hlift
  set q := imTailCLM 1 (γ t)
  set v' := euclideanTail (deriv γ t)
  set v0 := v'.ofLp 0
  set v1 := v'.ofLp 1
  set h00 := (redLevi φ₁ q e11 e11).re
  set h11 := (redLevi φ₁ q e21 e21).re
  set h01 := redLevi φ₁ q e11 e21
  have hpsd := redLevi_psd_2x2 hφ₁ hq (hφ₁_levi q hq)
  rw [re_redLevi_dim1_eq hφ₁ hq] at hlevi0
  have hid : (h00 + h11) * (h00 * Complex.normSq v0 + 2 * (conj v0 * v1 * h01).re +
      h11 * Complex.normSq v1) =
      Complex.normSq ((h00 : ℂ) * v0 + h01 * v1) +
      Complex.normSq (conj h01 * v0 + (h11 : ℂ) * v1) +
      (h00 * h11 - Complex.normSq h01) * (Complex.normSq v0 + Complex.normSq v1) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [hlevi0, mul_zero] at hid
  have hv_pos : 0 < Complex.normSq v0 + Complex.normSq v1 := by
    by_contra hle
    push Not at hle
    have h0 : Complex.normSq v0 = 0 := by
      linarith [Complex.normSq_nonneg v0, Complex.normSq_nonneg v1]
    have h1 : Complex.normSq v1 = 0 := by
      linarith [Complex.normSq_nonneg v0, Complex.normSq_nonneg v1]
    exact hv_ne (by
      ext i; fin_cases i
      · exact Complex.normSq_eq_zero.mp h0
      · exact Complex.normSq_eq_zero.mp h1)
  have hdet0 : leviDet φ₁ q = 0 := by
    rw [leviDet_eq]
    have hnn1 : 0 ≤ Complex.normSq ((h00 : ℂ) * v0 + h01 * v1) := Complex.normSq_nonneg _
    have hnn2 : 0 ≤ Complex.normSq (conj h01 * v0 + (h11 : ℂ) * v1) := Complex.normSq_nonneg _
    have hdet_nn : 0 ≤ h00 * h11 - Complex.normSq h01 := hpsd.2
    nlinarith
  exact (hinv q hq hdet0).2

/-! ### Complexification, Polarized Defining Function, and Segre Variety -/

/-- Coordinatewise complex conjugation on `EuclideanSpace ℂ (Fin n)`. -/
def conjVec {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun j ↦ conj (z.ofLp j)

lemma conjVec_ofLp {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    (conjVec z).ofLp j = conj (z.ofLp j) := rfl

lemma conjVec_conjVec {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    conjVec (conjVec z) = z := by
  ext j; simp [conjVec_ofLp]

lemma conjVec_zero {n : ℕ} : conjVec (0 : EuclideanSpace ℂ (Fin n)) = 0 := by
  ext j; simp [conjVec_ofLp]

lemma conjVec_sub {n : ℕ} (x y : EuclideanSpace ℂ (Fin n)) :
    conjVec (x - y) = conjVec x - conjVec y := by
  ext j; simp [conjVec_ofLp]

lemma norm_conjVec {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) : ‖conjVec z‖ = ‖z‖ := by
  simp only [EuclideanSpace.norm_eq, conjVec_ofLp, Complex.norm_conj]

lemma isometry_conjVec {n : ℕ} : Isometry (conjVec (n := n)) := by
  rw [isometry_iff_dist_eq]
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← conjVec_sub, norm_conjVec]

lemma conjVec_mem_ball {n : ℕ} {ρ : ℝ} {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) ρ) :
    conjVec z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) ρ := by
  simpa only [mem_ball_zero_iff, norm_conjVec] using hz

/-- Real-linear coordinate extraction `z ↦ (Re z_j, Im z_j)`. -/
private noncomputable def realCoordsCLM (m : ℕ) :
    EuclideanSpace ℂ (Fin (m + 2)) →L[ℝ] (Fin (m + 2) ⊕ Fin (m + 2) → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ match i with
    | Sum.inl j => Complex.reCLM.comp ((EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ)
    | Sum.inr j => Complex.imCLM.comp ((EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ)

/-- Real-linear inverse map `(x_j, y_j) ↦ (x_j + i y_j)_j`. -/
private noncomputable def realCoordsInvCLM (m : ℕ) :
    (Fin (m + 2) ⊕ Fin (m + 2) → ℝ) →L[ℝ] EuclideanSpace ℂ (Fin (m + 2)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun j ↦ (x (Sum.inl j) : ℂ) + (x (Sum.inr j) : ℂ) * I
      map_add' := fun x y ↦ by ext j; simp; ring
      map_smul' := fun c x ↦ by
        ext j; simp [Complex.real_smul]; ring }

private lemma realCoordsInv_realCoords (m : ℕ) (z : EuclideanSpace ℂ (Fin (m + 2))) :
    realCoordsInvCLM m (realCoordsCLM m z) = z := by
  ext j
  change ((z.ofLp j).re : ℂ) + ((z.ofLp j).im : ℂ) * I = z.ofLp j
  exact Complex.re_add_im _

private lemma norm_realCoords_le (m : ℕ) (z : EuclideanSpace ℂ (Fin (m + 2))) :
    ‖realCoordsCLM m z‖ ≤ ‖z‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg z)]
  rintro (j | j)
  · change ‖(z.ofLp j).re‖ ≤ ‖z‖
    exact (Complex.abs_re_le_norm (z.ofLp j)).trans (PiLp.norm_apply_le z j)
  · change ‖(z.ofLp j).im‖ ≤ ‖z‖
    exact (Complex.abs_im_le_norm (z.ofLp j)).trans (PiLp.norm_apply_le z j)

/-- Complex-linear polarization `(z, w) ↦ ((z_j + w_j) / 2, (z_j - w_j) / (2i))`. -/
private noncomputable def polarCLM (m : ℕ) :
    EuclideanSpace ℂ (Fin (m + 2)) × EuclideanSpace ℂ (Fin (m + 2)) →L[ℂ]
      (Fin (m + 2) ⊕ Fin (m + 2) → ℂ) :=
  ContinuousLinearMap.pi fun i ↦ match i with
    | Sum.inl j => ((2 : ℂ)⁻¹) •
        ((EuclideanSpace.proj (𝕜 := ℂ) j).comp (ContinuousLinearMap.fst ℂ _ _) +
         (EuclideanSpace.proj (𝕜 := ℂ) j).comp (ContinuousLinearMap.snd ℂ _ _))
    | Sum.inr j => ((2 * I : ℂ)⁻¹) •
        ((EuclideanSpace.proj (𝕜 := ℂ) j).comp (ContinuousLinearMap.fst ℂ _ _) -
         (EuclideanSpace.proj (𝕜 := ℂ) j).comp (ContinuousLinearMap.snd ℂ _ _))

private lemma realCoordsCLM_inl (m : ℕ) (z : EuclideanSpace ℂ (Fin (m + 2))) (j : Fin (m + 2)) :
    realCoordsCLM m z (Sum.inl j) = (z.ofLp j).re := rfl

private lemma realCoordsCLM_inr (m : ℕ) (z : EuclideanSpace ℂ (Fin (m + 2))) (j : Fin (m + 2)) :
    realCoordsCLM m z (Sum.inr j) = (z.ofLp j).im := rfl

private lemma polarCLM_inl (m : ℕ) (z w : EuclideanSpace ℂ (Fin (m + 2))) (j : Fin (m + 2)) :
    polarCLM m (z, w) (Sum.inl j) = (2 : ℂ)⁻¹ * (z.ofLp j + w.ofLp j) := rfl

private lemma polarCLM_inr (m : ℕ) (z w : EuclideanSpace ℂ (Fin (m + 2))) (j : Fin (m + 2)) :
    polarCLM m (z, w) (Sum.inr j) = (2 * I : ℂ)⁻¹ * (z.ofLp j - w.ofLp j) := rfl

private lemma star_polarCLM (m : ℕ) (z w : EuclideanSpace ℂ (Fin (m + 2))) :
    star (polarCLM m (z, w)) = polarCLM m (conjVec w, conjVec z) := by
  ext (j | j)
  · simp only [Pi.star_apply, polarCLM_inl, conjVec_ofLp, RCLike.star_def, map_mul, map_inv₀,
      map_ofNat, map_add]
    ring
  · simp only [Pi.star_apply, polarCLM_inr, conjVec_ofLp, RCLike.star_def, map_mul, map_inv₀,
      map_ofNat, Complex.conj_I, map_sub]
    field_simp [I_ne_zero]
    ring

private lemma polarCLM_conjVec (m : ℕ) (z : EuclideanSpace ℂ (Fin (m + 2))) :
    polarCLM m (z, conjVec z) = fun i ↦ ((realCoordsCLM m z i : ℝ) : ℂ) := by
  ext (j | j)
  · rw [polarCLM_inl, realCoordsCLM_inl, conjVec_ofLp, Complex.add_conj]
    push_cast; ring
  · rw [polarCLM_inr, realCoordsCLM_inr, conjVec_ofLp, Complex.sub_conj]
    push_cast; field_simp [I_ne_zero]

private lemma norm_polarCLM_le (m : ℕ) (z w : EuclideanSpace ℂ (Fin (m + 2))) :
    ‖polarCLM m (z, w)‖ ≤ (‖z‖ + ‖w‖) / 2 := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  rintro (j | j)
  · rw [polarCLM_inl, norm_mul, norm_inv, Complex.norm_ofNat]
    have h1 := (norm_add_le (z.ofLp j) (w.ofLp j)).trans
      (add_le_add (PiLp.norm_apply_le z j) (PiLp.norm_apply_le w j))
    linarith
  · rw [polarCLM_inr, norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
    have h1 := (norm_sub_le (z.ofLp j) (w.ofLp j)).trans
      (add_le_add (PiLp.norm_apply_le z j) (PiLp.norm_apply_le w j))
    linarith

/-- Polarized holomorphic defining function `R(z, w)` and implicit holomorphic Segre graph
`z₀ = h(z', w)` for a `GraphNormalForm`. -/
lemma exists_segre_graph {m L : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin (m + 2)))} {p : EuclideanSpace ℂ (Fin (m + 2))}
    (G : GraphNormalForm m L Ω p) :
    ∃ (ρ₁ ρ₂ : ℝ)
      (R : EuclideanSpace ℂ (Fin (m + 2)) × EuclideanSpace ℂ (Fin (m + 2)) → ℂ)
      (h : EuclideanSpace ℂ (Fin (m + 1)) × EuclideanSpace ℂ (Fin (m + 2)) → ℂ),
      0 < ρ₂ ∧ ρ₂ ≤ ρ₁ ∧ ρ₁ ≤ G.ρ ∧
      AnalyticOnNhd ℂ R (ball 0 ρ₁ ×ˢ ball 0 ρ₁) ∧
      (∀ z w, R (conjVec w, conjVec z) = conj (R (z, w))) ∧
      (∀ z ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ₁,
        R (z, conjVec z) = (graphDefFn G.φ z : ℂ)) ∧
      AnalyticOnNhd ℂ h (ball 0 ρ₁ ×ˢ ball 0 ρ₁) ∧
      h (0, 0) = 0 ∧
      (∀ z ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ₁,
        ∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ₁,
          R (z, w) = 0 ↔ z.ofLp 0 = h (euclideanTail z, w)) ∧
      (∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ₂,
        ∀ z' ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 1))) ρ₂,
          (normalSplitCLE (m + 1)).symm (h (z', conjVec w), z') ∈
            ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ₁ ∧
          R ((normalSplitCLE (m + 1)).symm (h (z', conjVec w), z'), conjVec w) = 0) := by
  let f_real : (Fin (m + 2) ⊕ Fin (m + 2) → ℝ) → ℝ :=
    fun x ↦ graphDefFn G.φ (realCoordsInvCLM m x)
  have hf_an0 : AnalyticAt ℝ f_real 0 := by
    have h0 : realCoordsInvCLM m 0 = 0 := map_zero _
    exact AnalyticAt.comp (g := graphDefFn G.φ) (f := realCoordsInvCLM m)
      (h0.symm ▸ analyticOnNhd_graphDefFn G.hφ_an 0 (mem_ball_self G.hρ))
      ((realCoordsInvCLM m).analyticAt 0)
  obtain ⟨r_c, hr_c, F_c, hFc_an, hFc_real, hFc_star⟩ := hf_an0.exists_complexification
  have hzero_c : (fun i : Fin (m + 2) ⊕ Fin (m + 2) ↦
      ((0 : Fin (m + 2) ⊕ Fin (m + 2) → ℝ) i : ℂ)) = 0 := by ext i; simp
  rw [hzero_c] at hFc_an
  let R : EuclideanSpace ℂ (Fin (m + 2)) × EuclideanSpace ℂ (Fin (m + 2)) → ℂ :=
    fun q ↦ F_c (polarCLM m q)
  let ρ_R : ℝ := min r_c G.ρ
  have hρ_R : 0 < ρ_R := lt_min hr_c G.hρ
  have hR_an : AnalyticOnNhd ℂ R (ball 0 ρ_R ×ˢ ball 0 ρ_R) := fun q hq ↦ by
    have hpol : polarCLM m q ∈ ball (0 : Fin (m + 2) ⊕ Fin (m + 2) → ℂ) r_c := by
      rw [mem_ball_zero_iff]
      have h1 : ‖q.1‖ < r_c := (mem_ball_zero_iff.mp hq.1).trans_le (min_le_left _ _)
      have h2 : ‖q.2‖ < r_c := (mem_ball_zero_iff.mp hq.2).trans_le (min_le_left _ _)
      exact (norm_polarCLM_le m q.1 q.2).trans_lt (by linarith)
    exact AnalyticAt.comp (g := F_c) (f := polarCLM m)
      (hFc_an _ hpol) ((polarCLM m).analyticAt q)
  have hR_symm : ∀ z w, R (conjVec w, conjVec z) = conj (R (z, w)) := fun z w ↦ by
    dsimp only [R]
    rw [← star_polarCLM, hFc_star]
    rfl
  have hR_diag : ∀ z ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ_R,
      R (z, conjVec z) = (graphDefFn G.φ z : ℂ) := fun z hz ↦ by
    have hrc : realCoordsCLM m z ∈ ball (0 : Fin (m + 2) ⊕ Fin (m + 2) → ℝ) r_c := by
      rw [mem_ball_zero_iff]
      exact (norm_realCoords_le m z).trans_lt ((mem_ball_zero_iff.mp hz).trans_le (min_le_left _ _))
    dsimp only [R]
    rw [polarCLM_conjVec, hFc_real _ hrc]
    simp [f_real, realCoordsInv_realCoords]
  -- Check `∂R/∂z₀(0, 0) ≠ 0` using `R(s e₀, s e₀) = s` and Hermitian symmetry.
  let e₀ : EuclideanSpace ℂ (Fin (m + 2)) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hR_diff0 : DifferentiableAt ℂ R (0, 0) :=
    (hR_an (0, 0) ⟨mem_ball_self hρ_R, mem_ball_self hρ_R⟩).differentiableAt
  let a : ℂ := fderiv ℂ R (0, 0) (e₀, 0)
  let b : ℂ := fderiv ℂ R (0, 0) (0, e₀)
  have hab : a + b = 1 := by
    let γ₁ : ℝ → EuclideanSpace ℂ (Fin (m + 2)) × EuclideanSpace ℂ (Fin (m + 2)) :=
      fun s ↦ ((s : ℂ) • e₀, (s : ℂ) • e₀)
    have hγ₁_d : HasDerivAt γ₁ (e₀, e₀) 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) • e₀) e₀ 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).smul_const e₀
      exact h1.prodMk h1
    have hcomp_d : HasDerivAt (R ∘ γ₁) (a + b) 0 := by
      have hR_r : HasFDerivAt R ((fderiv ℂ R (0, 0)).restrictScalars ℝ) (γ₁ 0) := by
        simpa [γ₁] using hR_diff0.hasFDerivAt.restrictScalars ℝ
      have hc := hR_r.comp_hasDerivAt 0 hγ₁_d
      have heq : (fderiv ℂ R (0, 0)).restrictScalars ℝ (e₀, e₀) = a + b := by
        change fderiv ℂ R (0, 0) (e₀, e₀) = a + b
        rw [show (e₀, e₀) = (e₀, 0) + (0, e₀) by simp, map_add]
      rwa [heq] at hc
    have hev : (R ∘ γ₁) =ᶠ[𝓝 (0 : ℝ)] fun s ↦ (s : ℂ) := by
      filter_upwards [ball_mem_nhds (0 : ℝ) hρ_R] with s hs
      have hse_b : (s : ℂ) • e₀ ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ_R := by
        rw [mem_ball_zero_iff, norm_smul, he₀_norm, mul_one, Complex.norm_real]
        exact mem_ball_zero_iff.mp hs
      have hconj_se : conjVec ((s : ℂ) • e₀) = (s : ℂ) • e₀ := by
        ext j
        by_cases hj : j = 0 <;> simp [conjVec_ofLp, e₀, hj]
      change R ((s : ℂ) • e₀, (s : ℂ) • e₀) = (s : ℂ)
      have hd := hR_diag _ hse_b
      rw [hconj_se] at hd
      rw [hd]
      have htail : euclideanTail ((s : ℂ) • e₀) = 0 := by
        rw [euclideanTail_smul, euclideanTail_single_zero, smul_zero]
      have h0 : (((s : ℂ) • e₀).ofLp 0) = (s : ℂ) := by simp [e₀]
      rw [graphDefFn_apply, h0, htail, Complex.ofReal_re, Complex.ofReal_im, G.hφ_zero, add_zero]
    have h1 : HasDerivAt (R ∘ γ₁) 1 0 :=
      (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).congr_of_eventuallyEq hev
    exact hcomp_d.unique h1
  have hba : b = conj a := by
    have hR_r : HasFDerivAt R ((fderiv ℂ R (0, 0)).restrictScalars ℝ) (0, 0) :=
      hR_diff0.hasFDerivAt.restrictScalars ℝ
    have h1 : HasDerivAt (fun s : ℝ ↦ R ((s : ℂ) • e₀, 0)) a 0 := by
      have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) • e₀) e₀ 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).smul_const e₀
      have hd : HasDerivAt (fun s : ℝ ↦ ((s : ℂ) • e₀, (0 : EuclideanSpace ℂ (Fin (m + 2)))))
          (e₀, 0) 0 := hlin.prodMk (hasDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℂ (Fin (m + 2))))
      have hR_r' : HasFDerivAt R ((fderiv ℂ R (0, 0)).restrictScalars ℝ)
          (((0 : ℝ) : ℂ) • e₀, (0 : EuclideanSpace ℂ (Fin (m + 2)))) := by simpa using hR_r
      exact hR_r'.comp_hasDerivAt 0 hd
    have h2 : HasDerivAt (fun s : ℝ ↦ R (0, (s : ℂ) • e₀)) b 0 := by
      have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) • e₀) e₀ 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).smul_const e₀
      have hd : HasDerivAt (fun s : ℝ ↦ ((0 : EuclideanSpace ℂ (Fin (m + 2))), (s : ℂ) • e₀))
          (0, e₀) 0 := (hasDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℂ (Fin (m + 2)))).prodMk hlin
      have hR_r' : HasFDerivAt R ((fderiv ℂ R (0, 0)).restrictScalars ℝ)
          ((0 : EuclideanSpace ℂ (Fin (m + 2))), ((0 : ℝ) : ℂ) • e₀) := by simpa using hR_r
      exact hR_r'.comp_hasDerivAt 0 hd
    have hconj_eq : (fun s : ℝ ↦ R (0, (s : ℂ) • e₀)) =
        fun s : ℝ ↦ conj (R ((s : ℂ) • e₀, 0)) := funext fun s ↦ by
      have hconj_se : conjVec ((s : ℂ) • e₀) = (s : ℂ) • e₀ := by
        ext j
        by_cases hj : j = 0 <;> simp [conjVec_ofLp, e₀, hj]
      have h := hR_symm ((s : ℂ) • e₀) 0
      simpa only [conjVec_zero, hconj_se] using h
    have h3 : HasDerivAt (fun s : ℝ ↦ conj (R ((s : ℂ) • e₀, 0))) (conj a) 0 :=
      (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 h1)
    rw [hconj_eq] at h2
    exact h2.unique h3
  have ha_ne : a ≠ 0 := by
    intro ha0
    rw [ha0, map_zero] at hba
    rw [ha0, hba, add_zero] at hab
    exact zero_ne_one hab
  -- Apply the analytic implicit root theorem to `f ((z', w), z₀) := R (split.symm (z₀, z'), w)`.
  let f_imp : (EuclideanSpace ℂ (Fin (m + 1)) × EuclideanSpace ℂ (Fin (m + 2))) × ℂ → ℂ :=
    fun q ↦ R ((normalSplitCLE (m + 1)).symm (q.2, q.1.1), q.1.2)
  have hf_imp_an : AnalyticAt ℂ f_imp ((0, 0), 0) := by
    have hmap : AnalyticAt ℂ
        (fun q : (EuclideanSpace ℂ (Fin (m + 1)) × EuclideanSpace ℂ (Fin (m + 2))) × ℂ ↦
          ((normalSplitCLE (m + 1)).symm (q.2, q.1.1), q.1.2)) ((0, 0), 0) := by
      have h1 : AnalyticAt ℂ
          (fun q : (EuclideanSpace ℂ (Fin (m + 1)) × EuclideanSpace ℂ (Fin (m + 2))) × ℂ ↦
            (q.2, q.1.1)) ((0, 0), 0) :=
        analyticAt_snd.prod (analyticAt_fst.comp analyticAt_fst)
      exact (((normalSplitCLE (m + 1)).symm.toContinuousLinearMap.analyticAt _).comp h1).prod
        (analyticAt_snd.comp analyticAt_fst)
    exact AnalyticAt.comp_of_eq (g := R)
      (hR_an (0, 0) ⟨mem_ball_self hρ_R, mem_ball_self hρ_R⟩) hmap (by simp [Prod.mk_zero_zero])
  have hf_imp_0 : f_imp ((0, 0), 0) = 0 := by
    have h0 : (normalSplitCLE (m + 1)).symm ((0 : ℂ), (0 : EuclideanSpace ℂ (Fin (m + 1)))) = 0 :=
      map_zero _
    change R ((normalSplitCLE (m + 1)).symm (0, 0), 0) = 0
    rw [h0]
    have hd := hR_diag 0 (mem_ball_self hρ_R)
    rw [conjVec_zero] at hd
    rw [hd]
    simp [graphDefFn_apply, G.hφ_zero]
  have hf_imp_der : deriv (fun z₀ : ℂ ↦ f_imp ((0, 0), z₀)) 0 ≠ 0 := by
    have hslice : (fun z₀ : ℂ ↦ f_imp ((0, 0), z₀)) = fun z₀ : ℂ ↦ R (z₀ • e₀, 0) := by
      funext z₀
      dsimp only [f_imp]
      congr 1
      refine Prod.ext ?_ rfl
      apply (normalSplitCLE (m + 1)).injective
      rw [(normalSplitCLE (m + 1)).apply_symm_apply]
      apply Prod.ext
      · change z₀ = (z₀ • e₀).ofLp 0; simp [e₀]
      · change 0 = euclideanTail (z₀ • e₀)
        rw [euclideanTail_smul, euclideanTail_single_zero, smul_zero]
    rw [hslice]
    have hd : HasDerivAt (fun z₀ : ℂ ↦ R (z₀ • e₀, 0)) a 0 := by
      have hlin : HasDerivAt (fun z₀ : ℂ ↦ z₀ • e₀) e₀ 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).smul_const e₀
      have hpair : HasDerivAt (fun z₀ : ℂ ↦ (z₀ • e₀, (0 : EuclideanSpace ℂ (Fin (m + 2)))))
          (e₀, 0) 0 := hlin.prodMk (hasDerivAt_const (0 : ℂ) (0 : EuclideanSpace ℂ (Fin (m + 2))))
      have hR_0 : HasFDerivAt R (fderiv ℂ R (0, 0))
          ((0 : ℂ) • e₀, (0 : EuclideanSpace ℂ (Fin (m + 2)))) := by
        simpa using hR_diff0.hasFDerivAt
      exact hR_0.comp_hasDerivAt 0 hpair
    rw [hd.deriv]
    exact ha_ne
  obtain ⟨h, hh_an0, hh0, _, hh_iff⟩ :=
    hf_imp_an.exists_analyticAt_eventually_eq_zero_iff hf_imp_0 hf_imp_der
  -- Extract uniform radii `ρ₁` and `ρ₂`.
  obtain ⟨r₁, hr₁, hr₁_an⟩ := Metric.mem_nhds_iff.mp hh_an0.eventually_analyticAt
  obtain ⟨r₂, hr₂, hr₂_iff⟩ := Metric.mem_nhds_iff.mp hh_iff
  let ρ₁ : ℝ := min ρ_R (min r₁ r₂)
  have hρ₁ : 0 < ρ₁ := lt_min hρ_R (lt_min hr₁ hr₂)
  have hρ₁_R : ρ₁ ≤ ρ_R := min_le_left _ _
  have hρ₁_G : ρ₁ ≤ G.ρ := hρ₁_R.trans (min_le_right _ _)
  have hh_an : AnalyticOnNhd ℂ h (ball 0 ρ₁ ×ˢ ball 0 ρ₁) := fun q hq ↦ by
    apply hr₁_an
    rw [mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right]
    exact max_lt ((mem_ball_zero_iff.mp hq.1).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      ((mem_ball_zero_iff.mp hq.2).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hR_iff : ∀ z ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ₁,
      ∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ₁,
        R (z, w) = 0 ↔ z.ofLp 0 = h (euclideanTail z, w) := by
    intro z hz w hw
    have hz_lt : ‖z‖ < r₂ := (mem_ball_zero_iff.mp hz).trans_le
      ((min_le_right _ _).trans (min_le_right _ _))
    have hw_lt : ‖w‖ < r₂ := (mem_ball_zero_iff.mp hw).trans_le
      ((min_le_right _ _).trans (min_le_right _ _))
    have hz_sq := norm_sq_eq_norm_zero_sq_add_norm_euclideanTail_sq z
    have hz0_lt : ‖z.ofLp 0‖ < r₂ := by
      have : ‖z.ofLp 0‖ ≤ ‖z‖ := by
        nlinarith [sq_nonneg ‖euclideanTail z‖, norm_nonneg (z.ofLp 0), norm_nonneg z]
      exact this.trans_lt hz_lt
    have hzt_lt : ‖euclideanTail z‖ < r₂ := by
      have : ‖euclideanTail z‖ ≤ ‖z‖ := by
        nlinarith [sq_nonneg ‖z.ofLp 0‖, norm_nonneg (euclideanTail z), norm_nonneg z]
      exact this.trans_lt hz_lt
    have hmem : ((euclideanTail z, w), z.ofLp 0) ∈ ball (((0, 0), 0) :
        (EuclideanSpace ℂ (Fin (m + 1)) × EuclideanSpace ℂ (Fin (m + 2))) × ℂ) r₂ := by
      rw [mem_ball, Prod.dist_eq, Prod.dist_eq, dist_zero_right, dist_zero_right, dist_zero_right]
      exact max_lt (max_lt hzt_lt hw_lt) hz0_lt
    have hrec : (normalSplitCLE (m + 1)).symm (z.ofLp 0, euclideanTail z) = z := by
      apply (normalSplitCLE (m + 1)).injective
      rw [(normalSplitCLE (m + 1)).apply_symm_apply]; rfl
    have heq : f_imp ((euclideanTail z, w), z.ofLp 0) = 0 ↔
        h (euclideanTail z, w) = z.ofLp 0 := hr₂_iff hmem
    change R ((normalSplitCLE (m + 1)).symm (z.ofLp 0, euclideanTail z), w) = 0 ↔ _ at heq
    rw [hrec] at heq
    exact heq.trans eq_comm
  -- Shrink `ρ₂ ≤ ρ₁` so `σ w z' ∈ ball 0 ρ₁` for `w, z' ∈ ball 0 ρ₂`.
  have hcont_σ : ContinuousAt
      (fun q : EuclideanSpace ℂ (Fin (m + 1)) × EuclideanSpace ℂ (Fin (m + 2)) ↦
        (normalSplitCLE (m + 1)).symm (h q, q.1)) (0, 0) :=
    (normalSplitCLE (m + 1)).symm.continuous.continuousAt.comp
      (hh_an0.continuousAt.prodMk continuous_fst.continuousAt)
  have hσ0 : (fun q : EuclideanSpace ℂ (Fin (m + 1)) × EuclideanSpace ℂ (Fin (m + 2)) ↦
      (normalSplitCLE (m + 1)).symm (h q, q.1)) (0, 0) = 0 := by
    dsimp only; rw [hh0]; exact map_zero _
  obtain ⟨r₃, hr₃, hr₃_sub⟩ := Metric.mem_nhds_iff.mp
    (hcont_σ.eventually (by rw [hσ0]; exact ball_mem_nhds 0 hρ₁))
  let ρ₂ : ℝ := min ρ₁ r₃
  have hρ₂ : 0 < ρ₂ := lt_min hρ₁ hr₃
  refine ⟨ρ₁, ρ₂, R, h, hρ₂, min_le_left _ _, hρ₁_G,
    hR_an.mono (prod_mono (ball_subset_ball hρ₁_R) (ball_subset_ball hρ₁_R)),
    hR_symm, fun z hz ↦ hR_diag z (ball_subset_ball hρ₁_R hz), hh_an, hh0, hR_iff, ?_⟩
  intro w hw z' hz'
  have hq_r3 : (z', conjVec w) ∈ ball ((0, 0) : EuclideanSpace ℂ (Fin (m + 1)) ×
      EuclideanSpace ℂ (Fin (m + 2))) r₃ := by
    rw [mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right, norm_conjVec]
    exact max_lt ((mem_ball_zero_iff.mp hz').trans_le (min_le_right _ _))
      ((mem_ball_zero_iff.mp hw).trans_le (min_le_right _ _))
  have hσ_mem : (normalSplitCLE (m + 1)).symm (h (z', conjVec w), z') ∈
      ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ₁ := hr₃_sub hq_r3
  refine ⟨hσ_mem, ?_⟩
  rw [hR_iff _ hσ_mem _ (conjVec_mem_ball (ball_subset_ball (min_le_left _ _) hw)),
    normalSplitCLE_symm_ofLp_zero, euclideanTail_normalSplitCLE_symm]

/-- **Segre invariance along a holomorphic curve**: if `γ : ball 0 ε → ball 0 ρ₁ ∩ {r = 0}` is
holomorphic, then `R (γ t, conjVec (γ s)) = 0` for all `t, s ∈ ball 0 ε`. -/
lemma segre_invariant_along_holoCurve {m : ℕ} {ρ₁ ε : ℝ} (hε : 0 < ε)
    {φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    {R : EuclideanSpace ℂ (Fin (m + 2)) × EuclideanSpace ℂ (Fin (m + 2)) → ℂ}
    (hR_an : AnalyticOnNhd ℂ R (ball 0 ρ₁ ×ˢ ball 0 ρ₁))
    (hR_diag : ∀ z ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ₁,
      R (z, conjVec z) = (graphDefFn φ z : ℂ))
    {γ : ℂ → EuclideanSpace ℂ (Fin (m + 2))} (hγ_an : AnalyticOnNhd ℂ γ (ball 0 ε))
    (hγ_mem : ∀ t ∈ ball (0 : ℂ) ε, γ t ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ₁ ∧
      graphDefFn φ (γ t) = 0) :
    ∀ t ∈ ball (0 : ℂ) ε, ∀ s ∈ ball (0 : ℂ) ε, R (γ t, conjVec (γ s)) = 0 := by
  -- Schwarz reflection `γs s := conjVec (γ (conj s))` is holomorphic on `ball 0 ε`.
  let γs : ℂ → EuclideanSpace ℂ (Fin (m + 2)) := fun s ↦ conjVec (γ (conj s))
  have hγs_mem : ∀ s ∈ ball (0 : ℂ) ε, γs s ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ₁ := by
    intro s hs
    have hcs : conj s ∈ ball (0 : ℂ) ε := by
      simpa only [mem_ball_zero_iff, Complex.norm_conj] using hs
    exact conjVec_mem_ball (hγ_mem (conj s) hcs).1
  have hγs_an : AnalyticOnNhd ℂ γs (ball 0 ε) := by
    refine DifferentiableOn.analyticOnNhd (fun s hs ↦ ?_) isOpen_ball
    have hcs : conj s ∈ ball (0 : ℂ) ε := by
      simpa only [mem_ball_zero_iff, Complex.norm_conj] using hs
    have hdiff_coord : ∀ j : Fin (m + 2),
        HasDerivAt (fun z : ℂ ↦ conj ((γ (conj z)).ofLp j))
          (conj (deriv (fun z : ℂ ↦ (γ z).ofLp j) (conj s))) s := by
      intro j
      have hf_an : AnalyticAt ℂ (fun z : ℂ ↦ (γ z).ofLp j) (conj s) :=
        ((EuclideanSpace.proj (𝕜 := ℂ) j).analyticAt _).comp (hγ_an (conj s) hcs)
      have hfd := hf_an.differentiableAt.hasDerivAt
      rw [hasDerivAt_iff_tendsto_slope] at hfd ⊢
      have hlim : Tendsto (fun z : ℂ ↦ conj (slope (fun w ↦ (γ w).ofLp j) (conj s) (conj z)))
          (𝓝[≠] s) (𝓝 (conj (deriv (fun w ↦ (γ w).ofLp j) (conj s)))) := by
        have hc : Tendsto conj (𝓝[≠] s) (𝓝[≠] (conj s)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (Complex.continuous_conj.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
          filter_upwards [self_mem_nhdsWithin] with z hz
          exact fun h ↦ hz (by simpa using congrArg conj h)
        exact Complex.continuous_conj.continuousAt.tendsto.comp (hfd.comp hc)
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z _
      simp [slope_def_field]
    have hpi : DifferentiableAt ℂ (fun z : ℂ ↦ fun j : Fin (m + 2) ↦ (γs z).ofLp j) s :=
      differentiableAt_pi.mpr fun j ↦ (hdiff_coord j).differentiableAt
    have heq : γs = fun z ↦ (EuclideanSpace.equiv (Fin (m + 2)) ℂ).symm
        (fun j ↦ (γs z).ofLp j) := rfl
    rw [heq]
    exact (((EuclideanSpace.equiv (Fin (m + 2)) ℂ).symm.toContinuousLinearMap.differentiableAt).comp
      s hpi).differentiableWithinAt
  -- Define `Φ(t, s) := R(γ t, γs s)` on `ball 0 ε ×ˢ ball 0 ε`.
  let Φ : ℂ × ℂ → ℂ := fun p ↦ R (γ p.1, γs p.2)
  have hΦ_an : AnalyticOnNhd ℂ Φ (ball 0 ε ×ˢ ball 0 ε) := fun p hp ↦
    AnalyticAt.comp (g := R) (f := fun q : ℂ × ℂ ↦ (γ q.1, γs q.2))
      (hR_an _ ⟨(hγ_mem p.1 hp.1).1, hγs_mem p.2 hp.2⟩)
      ((hγ_an p.1 hp.1).comp analyticAt_fst |>.prod ((hγs_an p.2 hp.2).comp analyticAt_snd))
  -- Real-variable identity theorem on `Ψ(u) := Φ(u 0 + I * u 1, u 0 - I * u 1)`.
  let L : (Fin 2 → ℂ) →L[ℂ] (ℂ × ℂ) :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) (0 : Fin 2) +
      I • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) (1 : Fin 2)).prod
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) (0 : Fin 2) -
      I • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) (1 : Fin 2))
  have hL_apply (u : Fin 2 → ℂ) : L u = (u 0 + I * u 1, u 0 - I * u 1) := rfl
  let Ψ : (Fin 2 → ℂ) → ℂ := fun u ↦ Φ (L u)
  have hΨ_an0 : AnalyticAt ℂ Ψ 0 := by
    have hL0 : L 0 = (0, 0) := map_zero L
    exact AnalyticAt.comp_of_eq (g := Φ) (f := L)
      (hΦ_an (0, 0) ⟨mem_ball_self hε, mem_ball_self hε⟩) (L.analyticAt 0) hL0
  have hΨ_real : ∀ᶠ x : Fin 2 → ℝ in 𝓝 0, Ψ (fun i ↦ (x i : ℂ)) = 0 := by
    filter_upwards [ball_mem_nhds (0 : Fin 2 → ℝ) (half_pos hε)] with x hx
    have hx0 : |x 0| < ε / 2 := (norm_le_pi_norm x 0).trans_lt (mem_ball_zero_iff.mp hx)
    have hx1 : |x 1| < ε / 2 := (norm_le_pi_norm x 1).trans_lt (mem_ball_zero_iff.mp hx)
    set t : ℂ := (x 0 : ℂ) + I * (x 1 : ℂ)
    have ht_mem : t ∈ ball (0 : ℂ) ε := by
      rw [mem_ball_zero_iff]
      have h1 := norm_add_le (x 0 : ℂ) (I * (x 1 : ℂ))
      rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs] at h1
      linarith
    have hL_val : L (fun i ↦ (x i : ℂ)) = (t, conj t) := by
      rw [hL_apply]
      apply Prod.ext
      · rfl
      · simp only [t, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
        ring
    dsimp only [Ψ]
    rw [hL_val]
    have hγs_conj : γs (conj t) = conjVec (γ t) := by simp [γs]
    dsimp only [Φ]
    rw [hγs_conj, hR_diag (γ t) (hγ_mem t ht_mem).1, (hγ_mem t ht_mem).2, Complex.ofReal_zero]
  have hΨ_ev0 : ∀ᶠ u in 𝓝 (0 : Fin 2 → ℂ), Ψ u = 0 := by
    have h0 : (fun i : Fin 2 ↦ ((0 : Fin 2 → ℝ) i : ℂ)) = 0 := by ext i; simp
    exact h0 ▸ (h0.symm ▸ hΨ_an0).eventually_eq_zero_of_eventually_real hΨ_real
  -- Pull back to `Φ =ᶠ[𝓝 (0, 0)] 0` via `L_inv (t, s) := ![(t + s) / 2, (t - s) / (2 * I)]`.
  let Linv : ℂ × ℂ → (Fin 2 → ℂ) := fun p ↦ ![(p.1 + p.2) / 2, (p.1 - p.2) / (2 * I)]
  have hLinv_cont : ContinuousAt Linv (0, 0) := by
    refine continuousAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact ((continuous_fst.add continuous_snd).div_const 2).continuousAt
    · exact ((continuous_fst.sub continuous_snd).div_const (2 * I)).continuousAt
  have hLinv0 : Linv (0, 0) = 0 := by
    ext i; fin_cases i <;> simp [Linv]
  have hL_Linv : ∀ p : ℂ × ℂ, L (Linv p) = p := fun p ↦ by
    rw [hL_apply]
    apply Prod.ext
    · dsimp only [Linv, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [I_ne_zero]; ring
    · dsimp only [Linv, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [I_ne_zero]; ring
  have hΦ_ev0 : Φ =ᶠ[𝓝 ((0, 0) : ℂ × ℂ)] 0 := by
    filter_upwards [hLinv_cont.eventually (hLinv0.symm ▸ hΨ_ev0)] with p hp
    change Φ p = 0
    simpa only [Ψ, hL_Linv p] using hp
  have hΦ_zero : ∀ p ∈ ball (0 : ℂ) ε ×ˢ ball (0 : ℂ) ε, Φ p = 0 :=
    hΦ_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      ((convex_ball (0 : ℂ) ε).prod (convex_ball (0 : ℂ) ε)).isPreconnected
      ⟨mem_ball_self hε, mem_ball_self hε⟩ hΦ_ev0
  intro t ht s hs
  have hcs : conj s ∈ ball (0 : ℂ) ε := by
    simpa only [mem_ball_zero_iff, Complex.norm_conj] using hs
  have h := hΦ_zero (t, conj s) ⟨ht, hcs⟩
  simpa only [Φ, γs, starRingEnd_self_apply] using h

/-! ### Finite-Type Contradiction & Baire-Free Finite Closed Union Helper -/

/-- No nonconstant holomorphic curve through `0` can lie inside `{graphDefFn G.φ = 0}`. -/
lemma not_holoCurve_through_zero_of_htype {m L : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin (m + 2)))} {p : EuclideanSpace ℂ (Fin (m + 2))}
    (G : GraphNormalForm m L Ω p) {ε : ℝ} (hε : 0 < ε)
    {γ : ℂ → EuclideanSpace ℂ (Fin (m + 2))} (hγ_an : AnalyticOnNhd ℂ γ (ball 0 ε))
    (hγ0 : γ 0 = 0) (hγ_r : ∀ t ∈ ball (0 : ℂ) ε, graphDefFn G.φ (γ t) = 0)
    (hγ_nc : ∃ t ∈ ball (0 : ℂ) ε, γ t ≠ 0) : False := by
  have hord : analyticOrderAt γ 0 ≠ ⊤ := by
    intro htop
    have hev : γ =ᶠ[𝓝 (0 : ℂ)] 0 := analyticOrderAt_eq_top.mp htop
    obtain ⟨t, ht, hne⟩ := hγ_nc
    exact hne (hγ_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) ε).isPreconnected (mem_ball_self hε) hev ht)
  let d : ℕ := 2 * L * analyticOrderNatAt γ 0 + 1
  have hO : Asymptotics.IsBigO (𝓝 (0 : ℂ))
      (fun ζ ↦ ((γ ζ).ofLp 0).re + G.φ (((γ ζ).ofLp 0).im, euclideanTail (γ ζ)))
      (fun ζ : ℂ ↦ ‖ζ‖ ^ d) := by
    have hev : (fun ζ ↦ ((γ ζ).ofLp 0).re + G.φ (((γ ζ).ofLp 0).im, euclideanTail (γ ζ)))
        =ᶠ[𝓝 (0 : ℂ)] 0 :=
      Filter.eventually_of_mem (ball_mem_nhds 0 hε) fun ζ hζ ↦ hγ_r ζ hζ
    exact (Asymptotics.isBigO_zero (fun ζ : ℂ ↦ ‖ζ‖ ^ d) (𝓝 (0 : ℂ))).congr' hev.symm
      EventuallyEq.rfl
  have hle := G.htype γ (hγ_an 0 (mem_ball_self hε)) hγ0 hord d hO
  have hcast : (d : ℝ) = (2 * (L : ℝ)) * (analyticOrderNatAt γ 0 : ℝ) + 1 := by
    dsimp only [d]; push_cast; ring
  linarith

/-- Baire-free finite union lemma: if `ball (0 : ℂ) r` is covered by the zero sets of finitely
many continuous functions `f : Fin k → ℂ → ℝ`, then some `f i` vanishes on a nonempty open subball
of `ball 0 r`. -/
lemma exists_subball_of_iUnion_zero :
    ∀ {k : ℕ} {r : ℝ}, 0 < r → ∀ {f : Fin k → ℂ → ℝ},
      (∀ i, ContinuousOn (f i) (ball 0 r)) →
      (∀ t ∈ ball (0 : ℂ) r, ∃ i : Fin k, f i t = 0) →
      ∃ (i : Fin k) (t₀ : ℂ) (δ : ℝ), t₀ ∈ ball (0 : ℂ) r ∧ 0 < δ ∧ ball t₀ δ ⊆ ball 0 r ∧
        ∀ t ∈ ball t₀ δ, f i t = 0 := by
  intro k
  induction k with
  | zero =>
    intro r hr _ _ hcov
    obtain ⟨i, _⟩ := hcov 0 (mem_ball_self hr)
    exact Fin.elim0 i
  | succ k ih =>
    intro r hr f hf hcov
    by_cases hall : ∀ t ∈ ball (0 : ℂ) r, f (Fin.last k) t = 0
    · exact ⟨Fin.last k, 0, r, mem_ball_self hr, hr, subset_rfl, hall⟩
    push Not at hall
    obtain ⟨t₁, ht₁, hne₁⟩ := hall
    have hcont := (hf (Fin.last k)).continuousAt (isOpen_ball.mem_nhds ht₁)
    obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp
      (inter_mem (isOpen_ball.mem_nhds ht₁) (hcont.eventually_ne hne₁))
    let g : Fin k → ℂ → ℝ := fun j u ↦ f j.castSucc (t₁ + u)
    have hg_cont : ∀ j, ContinuousOn (g j) (ball 0 δ₁) := fun j ↦
      (hf j.castSucc).comp (continuous_const.add continuous_id).continuousOn fun u hu ↦
        (hδ₁_sub (by simpa [mem_ball, dist_eq_norm] using hu)).1
    have hg_cov : ∀ u ∈ ball (0 : ℂ) δ₁, ∃ j : Fin k, g j u = 0 := by
      intro u hu
      have hu_b : t₁ + u ∈ ball t₁ δ₁ := by simpa [mem_ball, dist_eq_norm] using hu
      obtain ⟨i, hi⟩ := hcov (t₁ + u) (hδ₁_sub hu_b).1
      refine Fin.lastCases ?_ (fun j hj ↦ ⟨j, hj⟩) i hi
      intro hlast
      exact absurd hlast (hδ₁_sub hu_b).2
    obtain ⟨j, u₀, δ, hu₀, hδ, hδ_sub, hzero⟩ := ih hδ₁ hg_cont hg_cov
    have ht₀_b : t₁ + u₀ ∈ ball t₁ δ₁ := by simpa [mem_ball, dist_eq_norm] using hu₀
    refine ⟨j.castSucc, t₁ + u₀, δ, (hδ₁_sub ht₀_b).1, hδ, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hsub : t - t₁ ∈ ball u₀ δ := by simpa [mem_ball, dist_eq_norm, sub_sub] using ht
      have h1 : t - t₁ ∈ ball (0 : ℂ) δ₁ := hδ_sub hsub
      exact (hδ₁_sub (by simpa [mem_ball, dist_eq_norm] using h1)).1
    · have hsub : t - t₁ ∈ ball u₀ δ := by simpa [mem_ball, dist_eq_norm, sub_sub] using ht
      simpa [g, add_sub_cancel] using hzero (t - t₁) hsub

/-! ### Diederich–Fornæss Theorem 2 in `ℂ²` (`m = 0`) -/

/-- **Diederich–Fornæss Theorem 2 in `ℂ²` (`m = 0`)**: finite D'Angelo `1`-type at `0` implies
`{graphDefFn G.φ = 0}` contains no nonconstant holomorphic curve in some neighborhood of `0`. -/
theorem noHoloCurveOn_of_graphNormalForm_dim0 {L : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin 2))} {p : EuclideanSpace ℂ (Fin 2)}
    (G : GraphNormalForm 0 L Ω p) :
    ∃ ρ > 0, NoHoloCurveOn ρ G.φ := by
  obtain ⟨ρ₁, ρ₂, R, h, hρ₂, hρ₂_le, hρ₁_G, hR_an, _, hR_diag, hh_an, hh0, hR_iff, hσ_spec⟩ :=
    exists_segre_graph G
  by_contra hnone
  push Not at hnone
  -- For each `n : ℕ`, extract a nonconstant holomorphic curve `γ_n` in `ball 0 (min ρ₂ (1/(n+1)))`.
  have hex : ∀ n : ℕ, ∃ (ε : ℝ) (γ : ℂ → EuclideanSpace ℂ (Fin 2)),
      0 < ε ∧ AnalyticOnNhd ℂ γ (ball 0 ε) ∧
      (∀ t ∈ ball (0 : ℂ) ε, γ t ∈ ball (0 : EuclideanSpace ℂ (Fin 2)) (min ρ₂ (1 / (n + 1 : ℝ))) ∧
        graphDefFn G.φ (γ t) = 0) ∧
      ∃ t ∈ ball (0 : ℂ) ε, γ t ≠ γ 0 := by
    intro n
    have hrn : 0 < min ρ₂ (1 / (n + 1 : ℝ)) := lt_min hρ₂ (by positivity)
    have hno := hnone (min ρ₂ (1 / (n + 1 : ℝ))) hrn
    unfold NoHoloCurveOn at hno
    push Not at hno
    exact hno
  choose ε γ hε hγ_an hγ_mem hγ_nc using hex
  let e1 : ℂ →L[ℂ] EuclideanSpace ℂ (Fin 1) :=
    (ContinuousLinearMap.id ℂ ℂ).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℂ))
  have he1_norm (ζ : ℂ) : ‖e1 ζ‖ = ‖ζ‖ := by
    have he10 : ‖(EuclideanSpace.single (0 : Fin 1) (1 : ℂ) : EuclideanSpace ℂ (Fin 1))‖ = 1 := by
      simp
    simp [e1, norm_smul, he10]
  have he1_apply (z' : EuclideanSpace ℂ (Fin 1)) : e1 (z'.ofLp 0) = z' := by
    ext i; fin_cases i; simp [e1, PiLp.smul_apply]
  let σ : EuclideanSpace ℂ (Fin 2) → ℂ → EuclideanSpace ℂ (Fin 2) :=
    fun w ζ ↦ (normalSplitCLE 1).symm (h (e1 ζ, conjVec w), e1 ζ)
  -- For every `n`, the entire Segre slice `ζ ↦ σ (γ n 0) ζ` lies in `{graphDefFn G.φ = 0}`.
  have hslice_zero : ∀ n : ℕ, ∀ ζ ∈ ball (0 : ℂ) ρ₂, graphDefFn G.φ (σ (γ n 0) ζ) = 0 := by
    intro n
    have ha_mem : γ n 0 ∈ ball (0 : EuclideanSpace ℂ (Fin 2)) ρ₂ :=
      ball_subset_ball (min_le_left _ _) (hγ_mem n 0 (mem_ball_self (hε n))).1
    have hγ_ρ1 : ∀ t ∈ ball (0 : ℂ) (ε n),
        γ n t ∈ ball (0 : EuclideanSpace ℂ (Fin 2)) ρ₁ ∧ graphDefFn G.φ (γ n t) = 0 :=
      fun t ht ↦ ⟨ball_subset_ball ((min_le_left _ _).trans hρ₂_le) (hγ_mem n t ht).1,
        (hγ_mem n t ht).2⟩
    have hinv := segre_invariant_along_holoCurve (hε n) hR_an hR_diag (hγ_an n) hγ_ρ1
    -- Express `γ n t` as `σ (γ n 0) ((euclideanTail (γ n t)).ofLp 0)`.
    let g : ℂ → ℂ := fun t ↦ (euclideanTail (γ n t)).ofLp 0
    have hγ_eq : ∀ t ∈ ball (0 : ℂ) (ε n), γ n t = σ (γ n 0) (g t) := by
      intro t ht
      have hR0 : R (γ n t, conjVec (γ n 0)) = 0 := hinv t ht 0 (mem_ball_self (hε n))
      have h0_eq : (γ n t).ofLp 0 = h (euclideanTail (γ n t), conjVec (γ n 0)) :=
        (hR_iff _ (hγ_ρ1 t ht).1 _ (conjVec_mem_ball (hγ_ρ1 0 (mem_ball_self (hε n))).1)).mp hR0
      apply (normalSplitCLE 1).injective
      rw [(normalSplitCLE 1).apply_symm_apply]
      apply Prod.ext
      · change (γ n t).ofLp 0 = h (e1 (g t), conjVec (γ n 0))
        rw [h0_eq, he1_apply]
      · change euclideanTail (γ n t) = e1 (g t)
        exact (he1_apply _).symm
    let tailProj : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ :=
      (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).comp
        ((ContinuousLinearMap.snd ℂ ℂ _).comp (normalSplitCLE 1).toContinuousLinearMap)
    have hg_an : AnalyticOnNhd ℂ g (ball 0 (ε n)) := fun t ht ↦
      (tailProj.analyticAt (γ n t)).comp (hγ_an n t ht)
    -- `g` is nonconstant since `γ n` is nonconstant and `γ n t = σ (γ n 0) (g t)`.
    have hg_der : ∃ t₁ ∈ ball (0 : ℂ) (ε n), deriv g t₁ ≠ 0 := by
      by_contra hall0
      push Not at hall0
      obtain ⟨t₀, ht₀, hne₀⟩ := hγ_nc n
      have hconst := (convex_ball (0 : ℂ) (ε n)).is_const_of_fderivWithin_eq_zero
        hg_an.differentiableOn (fun t ht ↦ by
          rw [fderivWithin_eq_fderiv (isOpen_ball.uniqueDiffWithinAt ht)
            (hg_an t ht).differentiableAt,
            (hg_an t ht).differentiableAt.hasDerivAt.hasFDerivAt.fderiv, hall0 t ht]
          simp) ht₀ (mem_ball_self (hε n))
      have heq : γ n t₀ = γ n 0 := by
        rw [hγ_eq t₀ ht₀, hconst]
        exact (hγ_eq 0 (mem_ball_self (hε n))).symm
      exact hne₀ heq
    obtain ⟨t₁, ht₁, hder₁⟩ := hg_der
    have hopen_img : g '' ball (0 : ℂ) (ε n) ∈ 𝓝 (g t₁) :=
      (hg_an t₁ ht₁).hasStrictDerivAt.map_nhds_eq hder₁ ▸
        Filter.image_mem_map (isOpen_ball.mem_nhds ht₁)
    have hgt₁_mem : g t₁ ∈ ball (0 : ℂ) ρ₂ := by
      rw [mem_ball_zero_iff]
      have h1 : ‖g t₁‖ = ‖euclideanTail (γ n t₁)‖ := by rw [← he1_norm, he1_apply]
      have hsq := norm_sq_eq_norm_zero_sq_add_norm_euclideanTail_sq (γ n t₁)
      have h2 : ‖euclideanTail (γ n t₁)‖ ≤ ‖γ n t₁‖ := by
        nlinarith [sq_nonneg ‖(γ n t₁).ofLp 0‖, norm_nonneg (euclideanTail (γ n t₁)),
          norm_nonneg (γ n t₁)]
      have hlt : ‖γ n t₁‖ < ρ₂ :=
        (mem_ball_zero_iff.mp (hγ_mem n t₁ ht₁).1).trans_le (min_le_left _ _)
      exact (h1 ▸ h2).trans_lt hlt
    have hF_an : AnalyticOnNhd ℝ (fun ζ : ℂ ↦ graphDefFn G.φ (σ (γ n 0) ζ)) (ball 0 ρ₂) := by
      intro ζ hζ
      have he1_ζ : e1 ζ ∈ ball (0 : EuclideanSpace ℂ (Fin 1)) ρ₂ := by
        simpa only [mem_ball_zero_iff, he1_norm] using hζ
      have hσ_c : AnalyticAt ℂ (σ (γ n 0)) ζ := by
        have h1 : AnalyticAt ℂ (fun u : ℂ ↦ (e1 u, conjVec (γ n 0))) ζ :=
          (e1.analyticAt ζ).prod analyticAt_const
        have hh_u : AnalyticAt ℂ (fun u : ℂ ↦ h (e1 u, conjVec (γ n 0))) ζ :=
          AnalyticAt.comp (g := h)
            (hh_an (e1 ζ, conjVec (γ n 0)) ⟨ball_subset_ball hρ₂_le he1_ζ,
              conjVec_mem_ball (ball_subset_ball hρ₂_le ha_mem)⟩) h1
        exact ((normalSplitCLE 1).symm.toContinuousLinearMap.analyticAt _).comp
          (hh_u.prod (e1.analyticAt ζ))
      exact AnalyticAt.comp (g := graphDefFn G.φ) (f := σ (γ n 0))
        (analyticOnNhd_graphDefFn G.hφ_an _ (ball_subset_ball hρ₁_G (hσ_spec _ ha_mem _ he1_ζ).1))
        hσ_c.restrictScalars
    have hF_ev0 : (fun ζ : ℂ ↦ graphDefFn G.φ (σ (γ n 0) ζ)) =ᶠ[𝓝 (g t₁)] 0 := by
      filter_upwards [hopen_img] with ζ hζ
      rcases hζ with ⟨t, ht, rfl⟩
      rw [← hγ_eq t ht]
      exact (hγ_mem n t ht).2
    exact hF_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) ρ₂).isPreconnected hgt₁_mem hF_ev0
  -- Pass to `n → ∞` using `γ n 0 → 0`.
  have ha_lim : Tendsto (fun n : ℕ ↦ γ n 0) atTop (𝓝 (0 : EuclideanSpace ℂ (Fin 2))) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_zero_right]
    have hlt := (mem_ball_zero_iff.mp (hγ_mem n 0 (mem_ball_self (hε n))).1).trans_le
      (min_le_right _ _)
    have hle : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    exact hlt.trans_le hle |>.trans hN
  have hρ₁_pos : 0 < ρ₁ := lt_of_lt_of_le hρ₂ hρ₂_le
  have hσ0_zero : ∀ ζ ∈ ball (0 : ℂ) ρ₂, graphDefFn G.φ (σ 0 ζ) = 0 := by
    intro ζ hζ
    have he1_ζ : e1 ζ ∈ ball (0 : EuclideanSpace ℂ (Fin 1)) ρ₂ := by
      simpa only [mem_ball_zero_iff, he1_norm] using hζ
    have hσ_lim : Tendsto (fun n : ℕ ↦ σ (γ n 0) ζ) atTop (𝓝 (σ 0 ζ)) := by
      have hconj_lim : Tendsto (fun n : ℕ ↦ conjVec (γ n 0)) atTop (𝓝 (conjVec 0)) :=
        isometry_conjVec.continuous.continuousAt.tendsto.comp ha_lim
      have hc1 : Tendsto (fun n : ℕ ↦ (e1 ζ, conjVec (γ n 0))) atTop (𝓝 (e1 ζ, conjVec 0)) :=
        tendsto_const_nhds.prodMk_nhds hconj_lim
      have hh_c : ContinuousAt h (e1 ζ, conjVec 0) :=
        (hh_an (e1 ζ, conjVec 0) ⟨ball_subset_ball hρ₂_le he1_ζ,
          conjVec_mem_ball (mem_ball_self hρ₁_pos)⟩).continuousAt
      have hh_lim : Tendsto (fun n : ℕ ↦ h (e1 ζ, conjVec (γ n 0))) atTop
          (𝓝 (h (e1 ζ, conjVec 0))) := hh_c.tendsto.comp hc1
      exact (normalSplitCLE 1).symm.continuous.continuousAt.tendsto.comp
        (hh_lim.prodMk_nhds tendsto_const_nhds)
    have hr_c : ContinuousAt (graphDefFn G.φ) (σ 0 ζ) :=
      (analyticOnNhd_graphDefFn G.hφ_an _
        (ball_subset_ball hρ₁_G (hσ_spec 0 (mem_ball_self hρ₂) _ he1_ζ).1)).continuousAt
    exact tendsto_nhds_unique (hr_c.tendsto.comp hσ_lim)
      (tendsto_const_nhds.congr fun n ↦ (hslice_zero n ζ hζ).symm)
  -- `ζ ↦ σ 0 ζ` is a nonconstant holomorphic curve through `0` in `{graphDefFn G.φ = 0}`!
  have hσ0_an : AnalyticOnNhd ℂ (σ 0) (ball 0 ρ₂) := fun ζ hζ ↦ by
    have he1_ζ : e1 ζ ∈ ball (0 : EuclideanSpace ℂ (Fin 1)) ρ₂ := by
      simpa only [mem_ball_zero_iff, he1_norm] using hζ
    have hh_u : AnalyticAt ℂ (fun u : ℂ ↦ h (e1 u, conjVec 0)) ζ :=
      AnalyticAt.comp (g := h)
        (hh_an (e1 ζ, conjVec 0) ⟨ball_subset_ball hρ₂_le he1_ζ,
          conjVec_mem_ball (mem_ball_self hρ₁_pos)⟩)
        ((e1.analyticAt ζ).prod analyticAt_const)
    exact ((normalSplitCLE 1).symm.toContinuousLinearMap.analyticAt _).comp
      (hh_u.prod (e1.analyticAt ζ))
  have hσ0_at0 : σ 0 0 = 0 := by
    simp only [σ, map_zero, conjVec_zero, hh0]
    exact map_zero _
  have hσ0_nc : ∃ ζ ∈ ball (0 : ℂ) ρ₂, σ 0 ζ ≠ 0 := by
    refine ⟨((ρ₂ / 2 : ℝ) : ℂ), ?_, ?_⟩
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
    · intro h0
      have ht := congrArg (fun v ↦ (euclideanTail v).ofLp 0) h0
      simp only [σ, euclideanTail_normalSplitCLE_symm, euclideanTail_zero, PiLp.zero_apply] at ht
      have hval : (e1 ((ρ₂ / 2 : ℝ) : ℂ)).ofLp 0 = ((ρ₂ / 2 : ℝ) : ℂ) := by
        simp [e1]
      rw [hval] at ht
      have hr := congrArg Complex.re ht
      simp only [Complex.ofReal_re, Complex.zero_re] at hr
      linarith
  exact not_holoCurve_through_zero_of_htype G hρ₂ hσ0_an hσ0_at0 hσ0_zero hσ0_nc


end SegreVarietySec

end Complex
