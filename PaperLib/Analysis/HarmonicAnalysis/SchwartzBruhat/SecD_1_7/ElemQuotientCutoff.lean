/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_7.ElemQuotientSection

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Bruhat Partition-of-Unity Cutoff for Quotient Fiber Averaging

This module constructs the locally finite Bruhat cutoff `χ₀` and its strictly positive fiber
average `g₀` (`BruhatCutoff`, `exists_bruhatCutoff`) along a continuous affine-linear section of
an open surjection `q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂`.

## Main declarations

- `SchwartzBruhat.BruhatCutoff`, `SchwartzBruhat.exists_bruhatCutoff`
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ContDiff ENNReal NNReal Real

namespace SchwartzBruhat


section Surjectivity

private def latticePt {n₂ m₂ r₂ : ℕ} {F₂ : Type*}
    (k₂ : Fin n₂ → ℤ) (z₂ : Fin r₂ → ℤ) (a₂ : F₂) : ElemLieModel n₂ m₂ r₂ F₂ :=
  ((EuclideanSpace.equiv (Fin n₂) ℝ).symm (fun i ↦ (k₂ i : ℝ)), 0, z₂, a₂)

private lemma exists_latticePt_close {n₂ m₂ r₂ : ℕ} {F₂ : Type*} [AddCommGroup F₂]
    (y : ElemLieModel n₂ m₂ r₂ F₂) :
    ∃ (k₂ : Fin n₂ → ℤ) (z₂ : Fin r₂ → ℤ) (a₂ : F₂) (θ : EuclideanSpace ℝ (Fin m₂)),
      toContElem ((y.1 - (latticePt (m₂ := m₂) k₂ z₂ a₂).1), θ) 0 0 =
        y - latticePt (m₂ := m₂) k₂ z₂ a₂ ∧
      ‖y.1 - (latticePt (m₂ := m₂) k₂ z₂ a₂).1‖ ≤ Real.sqrt n₂ ∧ ‖θ‖ ≤ Real.sqrt m₂ := by
  let k₂ : Fin n₂ → ℤ := fun i ↦ ⌊y.1 i⌋
  let z₂ := y.2.2.1; let a₂ := y.2.2.2
  let y₀ := latticePt (m₂ := m₂) k₂ z₂ a₂
  let p := liftElem (y - y₀)
  have hnorm1 : ‖y.1 - y₀.1‖ ≤ Real.sqrt n₂ := by
    rw [EuclideanSpace.norm_eq]; refine Real.sqrt_le_sqrt ?_
    calc ∑ i : Fin n₂, ‖(y.1 - y₀.1) i‖ ^ 2 ≤ ∑ _i : Fin n₂, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h1 : 0 ≤ y.1 i - (k₂ i : ℝ) := sub_nonneg.2 (Int.floor_le _)
          have h2 : y.1 i - (k₂ i : ℝ) < 1 := sub_lt_iff_lt_add'.2 (Int.lt_floor_add_one _)
          change |y.1 i - (k₂ i : ℝ)| ^ 2 ≤ 1; rw [abs_of_nonneg h1]; nlinarith
      _ = n₂ := by simp
  have hnorm2 : ‖p.2‖ ≤ Real.sqrt m₂ := by
    rw [EuclideanSpace.norm_eq]; refine Real.sqrt_le_sqrt ?_
    calc ∑ j : Fin m₂, ‖p.2 j‖ ^ 2 ≤ ∑ _j : Fin m₂, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hj := (AddCircle.equivIco (1 : ℝ) 0 ((y - y₀).2.1 j)).2
          have h0 : 0 ≤ ((AddCircle.equivIco (1 : ℝ) 0 ((y - y₀).2.1 j)) : ℝ) := hj.1
          have h1 : ((AddCircle.equivIco (1 : ℝ) 0 ((y - y₀).2.1 j)) : ℝ) < 1 := by linarith [hj.2]
          change |((AddCircle.equivIco (1 : ℝ) 0 ((y - y₀).2.1 j)) : ℝ)| ^ 2 ≤ 1
          rw [abs_of_nonneg h0]; nlinarith
      _ = m₂ := by simp
  refine ⟨k₂, z₂, a₂, p.2, ?_, hnorm1, hnorm2⟩
  have hz : (y - y₀).2.2.1 = 0 := by change y.2.2.1 - z₂ = 0; simp [z₂]
  have ha : (y - y₀).2.2.2 = 0 := by change y.2.2.2 - a₂ = 0; simp [a₂]
  ext j
  · rfl
  · exact AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0) (y := (y - y₀).2.1 j)
  · exact (congrFun hz j).symm
  · exact ha.symm

private lemma iteratedFDeriv_eq_of_eventuallyEq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {x : E} (h : f =ᶠ[𝓝 x] g) (p : ℕ) :
    iteratedFDeriv ℝ p f x = iteratedFDeriv ℝ p g x := by
  obtain ⟨U, hUx, hUopen, hxU⟩ := mem_nhds_iff.1 h
  rw [← iteratedFDerivWithin_of_isOpen p hUopen hxU,
    iteratedFDerivWithin_congr (fun y hy ↦ hUx hy) hxU p,
    iteratedFDerivWithin_of_isOpen p hUopen hxU]

private lemma iteratedFDeriv_zero_fun {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : ℕ) (x : E) : iteratedFDeriv ℝ p (fun _ : E ↦ (0 : F)) x = 0 := by
  cases p with
  | zero => ext; simp
  | succ p' =>
    exact congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := E) (Nat.succ_ne_zero p') (0 : F)) x

private lemma contDiff_of_locallyFinite_sum {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*}
    (f : ι → E → F) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hloc : ∀ x₀ : E, ∃ (U : Set E) (S : Finset ι), U ∈ 𝓝 x₀ ∧
      ∀ i ∉ S, ∀ x ∈ U, f i x = 0) :
    ContDiff ℝ ∞ (fun x ↦ ∑' i, f i x) ∧
    ∀ (p : ℕ) (x : E),
      iteratedFDeriv ℝ p (fun y ↦ ∑' i, f i y) x = ∑' i, iteratedFDeriv ℝ p (f i) x := by
  classical
  have hlocal : ∀ x₀ : E, ∃ (U : Set E) (S : Finset ι), IsOpen U ∧ x₀ ∈ U ∧
      (∀ x ∈ U, (∑' i, f i x) = ∑ i ∈ S, f i x) ∧
      (∀ (p : ℕ), ∀ x ∈ U, (∑' i, iteratedFDeriv ℝ p (f i) x) =
        ∑ i ∈ S, iteratedFDeriv ℝ p (f i) x) := by
    intro x₀; obtain ⟨U₀, S, hU₀, hzero⟩ := hloc x₀
    obtain ⟨U, hUU₀, hUopen, hx₀U⟩ := mem_nhds_iff.1 hU₀
    refine ⟨U, S, hUopen, hx₀U, fun x hx ↦ tsum_eq_sum fun i hi ↦ hzero i hi x (hUU₀ hx),
      fun p x hx ↦ tsum_eq_sum fun i hi ↦ ?_⟩
    rw [iteratedFDeriv_eq_of_eventuallyEq
      (Filter.Eventually.mono (hUopen.mem_nhds hx) fun y hy ↦ hzero i hi y (hUU₀ hy)) p,
      iteratedFDeriv_zero_fun]
  refine ⟨contDiff_iff_contDiffAt.2 fun x₀ ↦ ?_, fun p x₀ ↦ ?_⟩
  · obtain ⟨U, S, hUopen, hx₀U, hsum, _⟩ := hlocal x₀
    exact (ContDiff.sum fun i _ ↦ hf i).contDiffAt.congr_of_eventuallyEq
      (Filter.Eventually.mono (hUopen.mem_nhds hx₀U) hsum)
  · obtain ⟨U, S, hUopen, hx₀U, hsum, hsum_d⟩ := hlocal x₀
    rw [iteratedFDeriv_eq_of_eventuallyEq (Filter.Eventually.mono (hUopen.mem_nhds hx₀U) hsum) p,
      hsum_d p x₀ hx₀U]
    clear hsum hsum_d hUopen hx₀U U
    induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact iteratedFDeriv_zero_fun p x₀
    | @insert a s has ih =>
      simp only [Finset.sum_insert has]
      change iteratedFDeriv ℝ p ((f a) + (fun x ↦ ∑ i ∈ s, f i x)) x₀ = _
      rw [iteratedFDeriv_add_apply ((hf a).contDiffAt.of_le (mod_cast le_top))
        ((ContDiff.sum fun i _ ↦ hf i).contDiffAt.of_le (mod_cast le_top)), ih]

private lemma tsum_ball_count_bound {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (R : ℝ) (hR : 0 ≤ R) :
    ∃ S : Finset (Fin n → ℤ),
      (∀ k ∉ S, ‖v - (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ (k i : ℝ))‖ > R) ∧
      (S.card : ℝ) ≤ (2 * R + 7) ^ n := by
  let M : ℕ := Nat.ceil R + 2
  let S₀ : Finset (Fin n → ℤ) :=
    Fintype.piFinset (fun i : Fin n ↦ Finset.Icc (⌊v i⌋ - M) (⌊v i⌋ + M))
  refine ⟨S₀, fun k hk ↦ ?_, ?_⟩
  · by_contra hle; push Not at hle; apply hk; rw [Fintype.mem_piFinset]; intro i
    have hpi := PiLp.norm_apply_le
      (v - (EuclideanSpace.equiv (Fin n) ℝ).symm (fun j ↦ (k j : ℝ))) i
    have hcoord : |v i - (k i : ℝ)| ≤ R := by simpa [Real.norm_eq_abs] using hpi.trans hle
    have hfl := Int.floor_le (v i); have hlt := Int.lt_floor_add_one (v i)
    have hM : R + 2 ≤ (M : ℝ) := by have := Nat.le_ceil R; push_cast [M]; linarith
    rw [abs_le] at hcoord; refine Finset.mem_Icc.2 ⟨?_, ?_⟩
    · exact_mod_cast (by push_cast; linarith : ((⌊v i⌋ - (M : ℤ) : ℤ) : ℝ) ≤ (k i : ℝ))
    · exact_mod_cast (by push_cast; linarith : (k i : ℝ) ≤ ((⌊v i⌋ + (M : ℤ) : ℤ) : ℝ))
  · have hcard : S₀.card = ∏ i : Fin n, (Finset.Icc (⌊v i⌋ - M) (⌊v i⌋ + M)).card := by simp [S₀]
    have hcard_each : ∀ i : Fin n,
        ((Finset.Icc (⌊v i⌋ - M) (⌊v i⌋ + M)).card : ℝ) ≤ 2 * R + 7 := fun i ↦ by
      rw [Int.card_Icc]
      have hM_le : (M : ℝ) < R + 3 := by
        have := Nat.ceil_lt_add_one hR; push_cast [M]; linarith
      have hpos : (0 : ℤ) ≤ ⌊v.ofLp i⌋ + (M : ℤ) + 1 - (⌊v.ofLp i⌋ - M) := by omega
      have hto : ((⌊v.ofLp i⌋ + (M : ℤ) + 1 - (⌊v.ofLp i⌋ - M)).toNat : ℝ) =
          ((⌊v.ofLp i⌋ + (M : ℤ) + 1 - (⌊v.ofLp i⌋ - M) : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hpos
      rw [hto]; push_cast; linarith
    rw [hcard]; push_cast
    calc ∏ i : Fin n, ((Finset.Icc (⌊v i⌋ - M) (⌊v i⌋ + M)).card : ℝ)
        ≤ ∏ _i : Fin n, (2 * R + 7) := by gcongr with i _; exact hcard_each i
      _ = (2 * R + 7) ^ n := by simp

/-- Bruhat partition-of-unity cutoff `χ₀` and strictly positive fiber average `g₀` for `q`. -/
structure BruhatCutoff {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [MeasurableSpace F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    (q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂)
    (μK : Measure q.toAddMonoidHom.ker) where
  /-- Smooth locally finite Bruhat cutoff on the domain model. -/
  χ₀ : ElemLieModel n₁ m₁ r₁ F₁ → ℝ
  /-- Fiber average of `χ₀` along `ker q`, descending to the codomain model. -/
  g₀ : ElemLieModel n₂ m₂ r₂ F₂ → ℝ
  /-- Linear support-weight distortion constant for `χ₀`. -/
  cSupp : ℝ
  /-- Support-weight constant `cSupp` is at least `1`. -/
  hC_supp : 1 ≤ cSupp
  /-- Uniform strictly positive lower bound on `g₀`. -/
  c₀ : ℝ
  /-- Strict positivity of `c₀`. -/
  hc₀ : 0 < c₀
  /-- Uniform derivative bounds on slices of `χ₀`. -/
  mCutoff : ℕ → ℝ
  /-- Nonnegativity of `mCutoff`. -/
  hM_χ_nn : ∀ j, 0 ≤ mCutoff j
  /-- Uniform derivative bounds on slices of `g₀`. -/
  mAvg : ℕ → ℝ
  /-- Nonnegativity of `mAvg`. -/
  hM_g_nn : ∀ j, 0 ≤ mAvg j
  /-- Smoothness of `χ₀` on each covering slice. -/
  hχ₀_slice : ∀ z a, ContDiff ℝ ∞ (fun p : ContPart n₁ m₁ ↦ χ₀ (toContElem p z a))
  /-- Uniform `C^j` derivative bound on slices of `χ₀`. -/
  hχ₀_deriv : ∀ j z a (p : ContPart n₁ m₁),
    ‖iteratedFDeriv ℝ j (fun p' ↦ χ₀ (toContElem p' z a)) p‖ ≤ mCutoff j
  /-- Support of each slice of `χ₀` controls domain weights by `cSupp` times image weights. -/
  hχ₀_supp : ∀ z a (p : ContPart n₁ m₁),
    p ∈ tsupport (fun p' : ContPart n₁ m₁ ↦ χ₀ (toContElem p' z a)) →
    elemWeight p.1 z ≤ cSupp *
      elemWeight (q (toContElem p z a)).1 (q (toContElem p z a)).2.2.1
  /-- Integrability and fiber-averaging identity relating `χ₀` and `g₀`. -/
  hg₀_eq : ∀ x, Integrable (fun h : q.toAddMonoidHom.ker ↦ χ₀ (h.1 + x)) μK ∧
    g₀ (q x) = ∫ h : q.toAddMonoidHom.ker, χ₀ (h.1 + x) ∂μK
  /-- Uniform positive lower bound `c₀ ≤ g₀ y`. -/
  hg₀_ge : ∀ y, c₀ ≤ g₀ y
  /-- Smoothness of `g₀` on each covering slice. -/
  hg₀_slice : ∀ z₂ a₂, ContDiff ℝ ∞ (fun p₂ : ContPart n₂ m₂ ↦ g₀ (toContElem p₂ z₂ a₂))
  /-- Uniform `C^j` derivative bound on slices of `g₀`. -/
  hg₀_deriv : ∀ j z₂ a₂ (p₂ : ContPart n₂ m₂),
    ‖iteratedFDeriv ℝ j (fun p₂' ↦ g₀ (toContElem p₂' z₂ a₂)) p₂‖ ≤ mAvg j

private def cutoffRadius {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    {q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂}
    (S : ElemQuotientSection q) : ℝ :=
  ‖S.s‖ * (Real.sqrt n₂ + Real.sqrt m₂ + 1) + 2

private lemma cutoffRadius_nonneg {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    {q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂}
    (S : ElemQuotientSection q) : 0 ≤ cutoffRadius S := by
  dsimp [cutoffRadius]; positivity

private def cutoffBump {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    {q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂}
    (S : ElemQuotientSection q) : ContDiffBump (0 : EuclideanSpace ℝ (Fin n₁)) where
  rIn := cutoffRadius S
  rOut := cutoffRadius S + 1
  rIn_pos := by dsimp [cutoffRadius]; positivity
  rIn_lt_rOut := by linarith

private abbrev CutoffLat (n₂ r₂ : ℕ) (F₂ : Type*) : Type _ :=
  (Fin n₂ → ℤ) × (Fin r₂ → ℤ) × F₂

private def cutoffKernel {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    {q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂}
    (S : ElemQuotientSection q) (x : ElemLieModel n₁ m₁ r₁ F₁) : ℝ :=
  @ite ℝ (x.2.2 = (0, 0)) (Classical.propDecidable _) (cutoffBump S x.1) 0

private lemma cutoffKernel_of_snd_eq {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    {q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂}
    (S : ElemQuotientSection q) {x : ElemLieModel n₁ m₁ r₁ F₁}
    (h : x.2.2 = (0, 0)) : cutoffKernel S x = cutoffBump S x.1 := by
  simp [cutoffKernel, h]

private lemma cutoffKernel_of_snd_ne {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    {q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂}
    (S : ElemQuotientSection q) {x : ElemLieModel n₁ m₁ r₁ F₁}
    (h : x.2.2 ≠ (0, 0)) : cutoffKernel S x = 0 := by
  simp [cutoffKernel, h]

private lemma cutoffKernel_snd_eq_of_ne_zero {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    {q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂}
    (S : ElemQuotientSection q) {x : ElemLieModel n₁ m₁ r₁ F₁}
    (hx : cutoffKernel S x ≠ 0) : x.2.2 = (0, 0) := by
  by_contra h0; exact hx (cutoffKernel_of_snd_ne S h0)

private lemma cutoffKernel_nonneg {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    {q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂}
    (S : ElemQuotientSection q) (x : ElemLieModel n₁ m₁ r₁ F₁) :
    0 ≤ cutoffKernel S x := by
  by_cases h : x.2.2 = (0, 0)
  · rw [cutoffKernel_of_snd_eq S h]; exact (cutoffBump S).nonneg
  · rw [cutoffKernel_of_snd_ne S h]

private lemma cutoffKernel_continuous {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    {q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂}
    (S : ElemQuotientSection q) : Continuous (cutoffKernel S) := by
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  have hU : IsOpen {x : ElemLieModel n₁ m₁ r₁ F₁ | x.2.2 = x₀.2.2} :=
    (isOpen_discrete ({x₀.2.2} : Set ((Fin r₁ → ℤ) × F₁))).preimage
      (continuous_snd.comp continuous_snd)
  by_cases hx₀ : x₀.2.2 = (0, 0)
  · exact ((cutoffBump S).continuous.comp continuous_fst).continuousAt.congr
      (Filter.Eventually.mono (hU.mem_nhds rfl) fun x (hx : x.2.2 = x₀.2.2) ↦
        (cutoffKernel_of_snd_eq S (hx.trans hx₀)).symm)
  · exact continuousAt_const.congr
      (Filter.Eventually.mono (hU.mem_nhds rfl) fun x (hx : x.2.2 = x₀.2.2) ↦
        (cutoffKernel_of_snd_ne S fun h0 ↦ hx₀ (hx.symm.trans h0)).symm)

private def cutoffLatPt {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    {q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂}
    (S : ElemQuotientSection q) (lam : CutoffLat n₂ r₂ F₂) : ElemLieModel n₁ m₁ r₁ F₁ :=
  S.sec ((EuclideanSpace.equiv (Fin n₂) ℝ).symm (fun i ↦ (lam.1 i : ℝ)), 0) lam.2.1 lam.2.2

private lemma cutoffLatPt_disc {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    {q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂}
    (S : ElemQuotientSection q) (lam : CutoffLat n₂ r₂ F₂) :
    (cutoffLatPt S lam).2.2 = S.σD (lam.2.1, lam.2.2) := by
  dsimp [cutoffLatPt]; rw [S.hSec_def]; rfl

private lemma sec_c_d_zero {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    {q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂}
    (S : ElemQuotientSection q) : (S.c (0, 0)).1 = 0 ∧ S.d (0, 0) = (0, 0) := by
  have h0 := S.hLift 0 0 0; rw [toContElem_zero, map_zero, map_zero, zero_add] at h0
  exact ⟨congrArg Prod.fst h0.symm, Prod.ext (congrArg (fun u ↦ u.2.2.1) h0.symm)
    (congrArg (fun u ↦ u.2.2.2) h0.symm)⟩

private lemma q_slice_diff {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    {q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂}
    (S : ElemQuotientSection q) (z : Fin r₁ → ℤ) (a : F₁) (p p' : ContPart n₁ m₁) :
    (q (toContElem p z a)).2.2 = (q (toContElem p' z a)).2.2 ∧
      ‖(q (toContElem p z a)).1 - (q (toContElem p' z a)).1‖ ≤
        S.cQuotient * (1 + ‖p.1 - p'.1‖) := by
  have hc0 := sec_c_d_zero S
  have hsub : toContElem p z a - toContElem p' z a = toContElem (p - p') 0 0 := by
    rw [← toContElem_sub, sub_self, sub_self]
  have hqeq : q (toContElem p z a) - q (toContElem p' z a) = q (toContElem (p - p') 0 0) := by
    rw [← map_sub, hsub]
  have hlift := S.hLift (p - p') 0 0; have hw := S.hWeight (p - p') 0 0
  refine ⟨?_, ?_⟩
  · have h0 : (q (toContElem (p - p') 0 0)).2.2 = (0, 0) := by rw [hlift, hc0.2]; rfl
    rw [← hqeq] at h0
    exact Prod.ext (sub_eq_zero.1 (congrArg Prod.fst h0))
      (sub_eq_zero.1 (congrArg Prod.snd h0))
  · have hw1 : ‖(S.L (p - p') + S.c (0, 0)).1‖ ≤ S.cQuotient * (1 + ‖(p - p').1‖) := by
      have hc0d : (S.d (0, 0)).1 = 0 := congrArg Prod.fst hc0.2
      change 1 + ‖(S.L (p - p') + S.c (0, 0)).1‖ + ∑ j : Fin r₂, |((S.d (0, 0)).1 j : ℝ)| ≤
        S.cQuotient * (1 + ‖(p - p').1‖ + ∑ i : Fin r₁, |((0 : Fin r₁ → ℤ) i : ℝ)|) at hw
      rw [hc0d] at hw; simp only [Pi.zero_apply, Int.cast_zero, abs_zero, Finset.sum_const_zero,
        add_zero] at hw
      exact le_trans (by linarith [norm_nonneg (S.L (p - p') + S.c (0, 0)).1]) hw
    have hfst_eq : (S.L (p - p') + S.c (0, 0)).1 =
        (q (toContElem p z a) - q (toContElem p' z a)).1 := by
      have h1 : (toContElem (S.L (p - p') + S.c (0, 0)) (S.d (0, 0)).1 (S.d (0, 0)).2).1 =
          (q (toContElem (p - p') 0 0)).1 := congrArg Prod.fst hlift.symm
      change (S.L (p - p') + S.c (0, 0)).1 = (q (toContElem (p - p') 0 0)).1 at h1
      rw [h1, ← hqeq]
    rwa [hfst_eq] at hw1

private lemma cutoff_loc_of_close {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    {q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂}
    (S : ElemQuotientSection q) (x : ElemLieModel n₁ m₁ r₁ F₁) (lam : CutoffLat n₂ r₂ F₂)
    {r : ℝ} (hza0 : (x - cutoffLatPt S lam).2.2 = (0, 0))
    (hx_norm : ‖(x - cutoffLatPt S lam).1‖ ≤ r) :
    ‖(q x).1 - (latticePt (m₂ := m₂) lam.1 lam.2.1 lam.2.2).1‖ ≤ S.cQuotient * (r + 1) ∧
      (q x).2.2 = (lam.2.1, lam.2.2) := by
  have hc0 := sec_c_d_zero S
  have hqdiff : q (x - cutoffLatPt S lam) = q x - latticePt (m₂ := m₂) lam.1 lam.2.1 lam.2.2 := by
    dsimp [cutoffLatPt]; rw [map_sub, S.hSec_eq]; rfl
  have hlift := S.hLift (liftElem (x - cutoffLatPt S lam)) 0 0
  have hl_eq : toContElem (liftElem (x - cutoffLatPt S lam)) 0 0 = x - cutoffLatPt S lam := by
    have hz := congrArg Prod.fst hza0; have ha := congrArg Prod.snd hza0
    ext j
    · rfl
    · exact AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0) (y := (x - cutoffLatPt S lam).2.1 j)
    · exact (congrFun hz j).symm
    · exact ha.symm
  rw [hl_eq, hqdiff] at hlift
  have hw := S.hWeight (liftElem (x - cutoffLatPt S lam)) 0 0
  have h1 : (S.L (liftElem (x - cutoffLatPt S lam)) + S.c (0, 0)).1 =
      (q x - latticePt (m₂ := m₂) lam.1 lam.2.1 lam.2.2).1 := congrArg Prod.fst hlift.symm
  have h2 : (S.d (0, 0)).1 = (q x - latticePt (m₂ := m₂) lam.1 lam.2.1 lam.2.2).2.2.1 :=
    congrArg (fun u ↦ u.2.2.1) hlift.symm
  have h3 : (S.d (0, 0)).2 = (q x - latticePt (m₂ := m₂) lam.1 lam.2.1 lam.2.2).2.2.2 :=
    congrArg (fun u ↦ u.2.2.2) hlift.symm
  rw [h1, h2] at hw
  have hnorm_q : ‖(q x).1 - (latticePt (m₂ := m₂) lam.1 lam.2.1 lam.2.2).1‖ ≤
      S.cQuotient * (r + 1) := by
    have hw' : 1 + ‖(q x).1 - (latticePt (m₂ := m₂) lam.1 lam.2.1 lam.2.2).1‖ ≤
        S.cQuotient * (1 + ‖(x - cutoffLatPt S lam).1‖) := by
      have h0 : (0 : ℝ) ≤ ∑ i : Fin r₂,
          |((q x - latticePt (m₂ := m₂) lam.1 lam.2.1 lam.2.2).2.2.1 i : ℝ)| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      change 1 + ‖(q x).1 - (latticePt (m₂ := m₂) lam.1 lam.2.1 lam.2.2).1‖ +
          ∑ i : Fin r₂, |((q x - latticePt (m₂ := m₂) lam.1 lam.2.1 lam.2.2).2.2.1 i : ℝ)| ≤
        S.cQuotient * (1 + ‖(x - cutoffLatPt S lam).1‖ + ∑ j : Fin r₁, |((0 : Fin r₁ → ℤ) j : ℝ)|)
        at hw
      simp only [Pi.zero_apply, Int.cast_zero, abs_zero, Finset.sum_const_zero, add_zero] at hw
      exact le_trans (by linarith) hw
    nlinarith [le_trans zero_le_one S.hC_q]
  have hdisc_eq : (q x).2.2 = (lam.2.1, lam.2.2) := by
    have hz' : (q x).2.2.1 - lam.2.1 = 0 := by
      change (q x - latticePt (m₂ := m₂) lam.1 lam.2.1 lam.2.2).2.2.1 = 0
      rw [← h2, congrArg Prod.fst hc0.2]
    have ha' : (q x).2.2.2 - lam.2.2 = 0 := by
      change (q x - latticePt (m₂ := m₂) lam.1 lam.2.1 lam.2.2).2.2.2 = 0
      rw [← h3, congrArg Prod.snd hc0.2]
    exact Prod.ext (sub_eq_zero.1 hz') (sub_eq_zero.1 ha')
  exact ⟨hnorm_q, hdisc_eq⟩

private lemma cutoffKernel_support_loc {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    {q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂}
    (S : ElemQuotientSection q) (x : ElemLieModel n₁ m₁ r₁ F₁) (lam : CutoffLat n₂ r₂ F₂)
    (hne : cutoffKernel S (x - cutoffLatPt S lam) ≠ 0) :
    ‖(q x).1 - (latticePt (m₂ := m₂) lam.1 lam.2.1 lam.2.2).1‖ ≤
      S.cQuotient * (cutoffRadius S + 2) ∧ (q x).2.2 = (lam.2.1, lam.2.2) := by
  have hza0 : (x - cutoffLatPt S lam).2.2 = (0, 0) :=
    cutoffKernel_snd_eq_of_ne_zero S hne
  have hbm : cutoffBump S (x - cutoffLatPt S lam).1 ≠ 0 := by
    rwa [cutoffKernel_of_snd_eq S hza0] at hne
  rw [← Function.mem_support, (cutoffBump S).support_eq, Metric.mem_ball, dist_zero_right] at hbm
  have h1 := cutoff_loc_of_close S x lam hza0 hbm.le
  have hrOut : (cutoffBump S).rOut + 1 = cutoffRadius S + 2 := by dsimp [cutoffBump]; ring
  rwa [hrOut] at h1

private lemma cutoff_za_eq_iff {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    {q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂}
    (S : ElemQuotientSection q) (z : Fin r₁ → ℤ) (a : F₁) (lam : CutoffLat n₂ r₂ F₂)
    (p : ContPart n₁ m₁) :
    (toContElem p z a - cutoffLatPt S lam).2.2 = (0, 0) ↔ (z, a) = S.σD (lam.2.1, lam.2.2) := by
  constructor
  · intro h0
    have h0' : (z, a) - (cutoffLatPt S lam).2.2 = (0, 0) := h0
    rw [cutoffLatPt_disc] at h0'
    exact sub_eq_zero.mp h0'
  · intro hza
    change (z, a) - (cutoffLatPt S lam).2.2 = (0, 0)
    rw [cutoffLatPt_disc, hza, sub_self]; rfl

private lemma cutoffKernel_slice_contDiff {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    {q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂}
    (S : ElemQuotientSection q) (lam : CutoffLat n₂ r₂ F₂) (z : Fin r₁ → ℤ) (a : F₁) :
    ContDiff ℝ ∞
      (fun p : ContPart n₁ m₁ ↦ cutoffKernel S (toContElem p z a - cutoffLatPt S lam)) := by
  by_cases hza : (z, a) = S.σD (lam.2.1, lam.2.2)
  · have heq : (fun p : ContPart n₁ m₁ ↦
        cutoffKernel S (toContElem p z a - cutoffLatPt S lam)) =
        fun p ↦ cutoffBump S (p.1 - (cutoffLatPt S lam).1) := funext fun p ↦
      cutoffKernel_of_snd_eq S ((cutoff_za_eq_iff S z a lam p).2 hza)
    rw [heq]; exact (cutoffBump S).contDiff.comp (contDiff_fst.sub contDiff_const)
  · have heq : (fun p : ContPart n₁ m₁ ↦
        cutoffKernel S (toContElem p z a - cutoffLatPt S lam)) = fun _ ↦ 0 := funext fun p ↦
      cutoffKernel_of_snd_ne S fun h0 ↦ hza ((cutoff_za_eq_iff S z a lam p).1 h0)
    rw [heq]; exact contDiff_const

private def bruhatChi0 {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    {q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂}
    (S : ElemQuotientSection q) (x : ElemLieModel n₁ m₁ r₁ F₁) : ℝ :=
  ∑' lam : CutoffLat n₂ r₂ F₂, cutoffKernel S (x - cutoffLatPt S lam)

private lemma bruhatChi0_nonneg {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    {q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂}
    (S : ElemQuotientSection q) (x : ElemLieModel n₁ m₁ r₁ F₁) : 0 ≤ bruhatChi0 S x :=
  tsum_nonneg fun _ ↦ cutoffKernel_nonneg S _

private lemma bruhatChi0_fin_open {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    {q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂}
    (S : ElemQuotientSection q) (x₀ : ElemLieModel n₁ m₁ r₁ F₁) :
    ∃ (U : Set (ElemLieModel n₁ m₁ r₁ F₁)) (F_lat : Finset (CutoffLat n₂ r₂ F₂)),
      IsOpen U ∧ x₀ ∈ U ∧ ∀ lam ∉ F_lat, ∀ x ∈ U, cutoffKernel S (x - cutoffLatPt S lam) = 0 := by
  let V : Set (ElemLieModel n₂ m₂ r₂ F₂) :=
    Metric.ball (q x₀).1 1 ×ˢ (Set.univ ×ˢ {((q x₀).2.2.1, (q x₀).2.2.2)})
  have hV_open : IsOpen V := Metric.isOpen_ball.prod (isOpen_univ.prod (isOpen_discrete _))
  have hCq0 : 0 ≤ S.cQuotient := by linarith [S.hC_q]
  have hR0 : 0 ≤ cutoffRadius S := cutoffRadius_nonneg S
  obtain ⟨S_k, hS_k, _⟩ :=
    tsum_ball_count_bound (q x₀).1 (S.cQuotient * (cutoffRadius S + 2) + 1) (by positivity)
  refine ⟨q ⁻¹' V, S_k ×ˢ {((q x₀).2.2.1, (q x₀).2.2.2)}, hV_open.preimage q.continuous,
    by simp [V, Metric.mem_ball, dist_self], fun lam hlam x hx ↦ ?_⟩
  by_contra hne
  have hloc := cutoffKernel_support_loc S x lam hne
  have hqx1 : ‖(q x).1 - (q x₀).1‖ < 1 := by simpa [V, Metric.mem_ball, dist_eq_norm] using hx.1
  have hqx2 : (q x).2.2 = (q x₀).2.2 := by simpa [V] using hx.2.2
  apply hlam; rw [Finset.mem_product, Finset.mem_singleton]
  refine ⟨?_, show (lam.2.1, lam.2.2) = _ by rw [← hloc.2, hqx2]⟩
  by_contra hkS
  have hgt := hS_k lam.1 hkS
  have htri : ‖(q x₀).1 - (latticePt (m₂ := m₂) lam.1 lam.2.1 lam.2.2).1‖ ≤
      ‖(q x).1 - (q x₀).1‖ + ‖(q x).1 - (latticePt (m₂ := m₂) lam.1 lam.2.1 lam.2.2).1‖ := by
    rw [show (q x₀).1 - (latticePt (m₂ := m₂) lam.1 lam.2.1 lam.2.2).1 =
      ((q x).1 - (latticePt (m₂ := m₂) lam.1 lam.2.1 lam.2.2).1) - ((q x).1 - (q x₀).1) by abel]
    exact (norm_sub_le _ _).trans_eq (add_comm _ _)
  change ‖(q x₀).1 - (EuclideanSpace.equiv (Fin n₂) ℝ).symm (fun i ↦ (lam.1 i : ℝ))‖ ≤ _ at htri
  linarith [hloc.1]

private lemma bruhatChi0_continuous {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    {q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂}
    (S : ElemQuotientSection q) : Continuous (bruhatChi0 S) :=
  continuous_iff_continuousAt.2 fun x₀ ↦ by
    obtain ⟨U, F_lat, hU_open, hx₀U, hzero⟩ := bruhatChi0_fin_open S x₀
    have hsum_cont : Continuous fun x ↦ ∑ lam ∈ F_lat, cutoffKernel S (x - cutoffLatPt S lam) :=
      continuous_finsetSum _ fun lam _ ↦
        (cutoffKernel_continuous S).comp (continuous_id.sub continuous_const)
    exact hsum_cont.continuousAt.congr
      (Filter.Eventually.mono (hU_open.mem_nhds hx₀U) fun x hx ↦
        (tsum_eq_sum fun lam hlam ↦ hzero lam hlam x hx).symm)

private lemma bruhatChi0_fin_on_ball {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    {q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂}
    (S : ElemQuotientSection q) (z : Fin r₁ → ℤ) (a : F₁) (p₀ : ContPart n₁ m₁) :
    ∃ F_lat : Finset (CutoffLat n₂ r₂ F₂), ∀ lam ∉ F_lat, ∀ p ∈ Metric.ball p₀ 1,
      cutoffKernel S (toContElem p z a - cutoffLatPt S lam) = 0 := by
  let x₀ := toContElem p₀ z a
  have hCq0 : 0 ≤ S.cQuotient := by linarith [S.hC_q]
  have hR0 : 0 ≤ cutoffRadius S := cutoffRadius_nonneg S
  obtain ⟨S_k, hS_k, _⟩ :=
    tsum_ball_count_bound (q x₀).1
      (S.cQuotient * (cutoffRadius S + 2) + S.cQuotient * 2) (by positivity)
  refine ⟨S_k ×ˢ {((q x₀).2.2.1, (q x₀).2.2.2)}, fun lam hlam p hp ↦ ?_⟩
  by_contra hne; have hloc := cutoffKernel_support_loc S (toContElem p z a) lam hne
  have hqd := q_slice_diff S z a p p₀
  have hnorm_p : ‖p.1 - p₀.1‖ ≤ 1 :=
    (norm_fst_le _).trans (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hp))
  apply hlam; rw [Finset.mem_product, Finset.mem_singleton]
  refine ⟨?_, show (lam.2.1, lam.2.2) = _ by rw [← hloc.2, hqd.1]⟩
  by_contra hkS; have hgt := hS_k lam.1 hkS
  have htri : ‖(q x₀).1 - (latticePt (m₂ := m₂) lam.1 lam.2.1 lam.2.2).1‖ ≤
      ‖(q (toContElem p z a)).1 - (q x₀).1‖ +
        ‖(q (toContElem p z a)).1 - (latticePt (m₂ := m₂) lam.1 lam.2.1 lam.2.2).1‖ := by
    rw [show (q x₀).1 - (latticePt (m₂ := m₂) lam.1 lam.2.1 lam.2.2).1 =
      ((q (toContElem p z a)).1 - (latticePt (m₂ := m₂) lam.1 lam.2.1 lam.2.2).1) -
        ((q (toContElem p z a)).1 - (q x₀).1) by abel]
    exact (norm_sub_le _ _).trans_eq (add_comm _ _)
  have hq2 : ‖(q (toContElem p z a)).1 - (q x₀).1‖ ≤ S.cQuotient * 2 :=
    hqd.2.trans (mul_le_mul_of_nonneg_left (by linarith) hCq0)
  change ‖(q x₀).1 - (EuclideanSpace.equiv (Fin n₂) ℝ).symm (fun i ↦ (lam.1 i : ℝ))‖ ≤ _ at htri
  linarith [hloc.1]

private lemma bruhatChi0_slice {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    {q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂}
    (S : ElemQuotientSection q) (z : Fin r₁ → ℤ) (a : F₁) :
    ContDiff ℝ ∞ (fun p : ContPart n₁ m₁ ↦ bruhatChi0 S (toContElem p z a)) ∧
      ∀ (p_ord : ℕ) (p : ContPart n₁ m₁),
        iteratedFDeriv ℝ p_ord (fun p' ↦ bruhatChi0 S (toContElem p' z a)) p =
          ∑' lam : CutoffLat n₂ r₂ F₂,
            iteratedFDeriv ℝ p_ord (fun p' ↦ cutoffKernel S (toContElem p' z a - cutoffLatPt S lam))
              p :=
  contDiff_of_locallyFinite_sum
    (fun lam p ↦ cutoffKernel S (toContElem p z a - cutoffLatPt S lam))
    (fun lam ↦ cutoffKernel_slice_contDiff S lam z a) fun p₀ ↦ by
      obtain ⟨F_lat, hF_lat⟩ := bruhatChi0_fin_on_ball S z a p₀
      exact ⟨Metric.ball p₀ 1, F_lat, Metric.ball_mem_nhds p₀ zero_lt_one, hF_lat⟩

private lemma bruhatChi0_deriv_bound {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    {q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂}
    (S : ElemQuotientSection q) (p_ord : ℕ) :
    ∃ M_χ : ℝ, 0 ≤ M_χ ∧ ∀ z a (p : ContPart n₁ m₁),
      ‖iteratedFDeriv ℝ p_ord (fun p' ↦ bruhatChi0 S (toContElem p' z a)) p‖ ≤ M_χ := by
  obtain ⟨B_p, hB_p⟩ :=
    ((cutoffBump S).contDiff.continuous_iteratedFDeriv (mod_cast le_top)).norm
      |>.bddAbove_range_of_hasCompactSupport
        (((cutoffBump S).hasCompactSupport.iteratedFDeriv p_ord).comp_left norm_zero)
  let B_p' := max B_p 0
  have hB_p' : ∀ v, ‖iteratedFDeriv ℝ p_ord (cutoffBump S : EuclideanSpace ℝ (Fin n₁) → ℝ) v‖ ≤
      B_p' := fun v ↦ (hB_p ⟨v, rfl⟩).trans (le_max_left _ _)
  have hCq0 : 0 ≤ S.cQuotient := by linarith [S.hC_q]
  have hR0 : 0 ≤ cutoffRadius S := cutoffRadius_nonneg S
  let N_lat : ℝ := (2 * (S.cQuotient * (cutoffRadius S + 3)) + 7) ^ n₂
  have hN_lat_nn : 0 ≤ N_lat := by positivity
  refine ⟨N_lat * B_p', mul_nonneg hN_lat_nn (le_max_right _ _), fun z a p ↦ ?_⟩
  rw [(bruhatChi0_slice S z a).2 p_ord p]
  obtain ⟨S_k, hS_k, hS_card⟩ := tsum_ball_count_bound (q (toContElem p z a)).1
    (S.cQuotient * (cutoffRadius S + 3)) (by positivity)
  let F_lat : Finset (CutoffLat n₂ r₂ F₂) :=
    S_k ×ˢ {((q (toContElem p z a)).2.2.1, (q (toContElem p z a)).2.2.2)}
  have hzero_out : ∀ lam ∉ F_lat,
      iteratedFDeriv ℝ p_ord (fun p' ↦ cutoffKernel S (toContElem p' z a - cutoffLatPt S lam)) p =
        0 := fun lam hlam ↦ by
    by_cases hza : (z, a) = S.σD (lam.2.1, lam.2.2)
    · have hdist : ‖p.1 - (cutoffLatPt S lam).1‖ > cutoffRadius S + 2 := by
        by_contra hle; push Not at hle
        have hloc := cutoff_loc_of_close S (toContElem p z a) lam
          ((cutoff_za_eq_iff S z a lam p).2 hza) hle
        apply hlam; rw [Finset.mem_product, Finset.mem_singleton]
        refine ⟨?_, show (lam.2.1, lam.2.2) = _ from hloc.2.symm⟩
        by_contra hkS
        have hgt := hS_k lam.1 hkS
        change S.cQuotient * (cutoffRadius S + 3) <
          ‖(q (toContElem p z a)).1 - (latticePt (m₂ := m₂) lam.1 lam.2.1 lam.2.2).1‖ at hgt
        linarith [hloc.1]
      have hconst : (fun p' : ContPart n₁ m₁ ↦
            cutoffKernel S (toContElem p' z a - cutoffLatPt S lam)) =ᶠ[𝓝 p] (fun _ ↦ 0) := by
        filter_upwards [Metric.ball_mem_nhds p zero_lt_one] with p' hp'
        have hp1 : ‖p.1 - p'.1‖ < 1 := (norm_fst_le _).trans_lt
          (by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hp')
        have hnorm' : ‖p'.1 - (cutoffLatPt S lam).1‖ ≥ cutoffRadius S + 1 := by
          have htri : ‖p.1 - (cutoffLatPt S lam).1‖ ≤
              ‖p.1 - p'.1‖ + ‖p'.1 - (cutoffLatPt S lam).1‖ := by
            rw [show p.1 - (cutoffLatPt S lam).1 =
              (p.1 - p'.1) + (p'.1 - (cutoffLatPt S lam).1) by abel]
            exact norm_add_le _ _
          linarith
        rw [cutoffKernel_of_snd_eq S ((cutoff_za_eq_iff S z a lam p').2 hza)]
        exact (cutoffBump S).zero_of_le_dist (by
          change (cutoffBump S).rOut ≤ dist (p'.1 - (cutoffLatPt S lam).1) 0
          rw [dist_zero_right]; exact hnorm')
      rw [iteratedFDeriv_eq_of_eventuallyEq hconst p_ord, iteratedFDeriv_zero_fun]
    · have heq : (fun p' : ContPart n₁ m₁ ↦
          cutoffKernel S (toContElem p' z a - cutoffLatPt S lam)) = fun _ ↦ 0 :=
        funext fun p' ↦ cutoffKernel_of_snd_ne S fun h0 ↦ hza ((cutoff_za_eq_iff S z a lam p').1 h0)
      rw [heq]; exact iteratedFDeriv_zero_fun p_ord p
  rw [tsum_eq_sum hzero_out]
  have hterm_le : ∀ lam ∈ F_lat,
      ‖iteratedFDeriv ℝ p_ord (fun p' ↦ cutoffKernel S (toContElem p' z a - cutoffLatPt S lam)) p‖ ≤
        B_p' := fun lam _ ↦ by
    by_cases hza : (z, a) = S.σD (lam.2.1, lam.2.2)
    · have heq : (fun p' : ContPart n₁ m₁ ↦
            cutoffKernel S (toContElem p' z a - cutoffLatPt S lam)) =
          (fun v ↦ cutoffBump S (v - (cutoffLatPt S lam).1)) ∘
            ContinuousLinearMap.fst ℝ _ _ :=
        funext fun p' ↦ cutoffKernel_of_snd_eq S ((cutoff_za_eq_iff S z a lam p').2 hza)
      rw [heq]
      have h1 :
          ‖iteratedFDeriv ℝ p_ord
              ((fun v : EuclideanSpace ℝ (Fin n₁) ↦ cutoffBump S (v - (cutoffLatPt S lam).1)) ∘
                ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n₁))
                  (EuclideanSpace ℝ (Fin m₁))) p‖ ≤
            ‖iteratedFDeriv ℝ p_ord (fun v : EuclideanSpace ℝ (Fin n₁) ↦
                cutoffBump S (v - (cutoffLatPt S lam).1)) p.1‖ *
              ‖ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n₁))
                (EuclideanSpace ℝ (Fin m₁))‖ ^ p_ord :=
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n₁))
          (EuclideanSpace ℝ (Fin m₁))).norm_iteratedFDeriv_comp_right_le
          (f := fun v : EuclideanSpace ℝ (Fin n₁) ↦ cutoffBump S (v - (cutoffLatPt S lam).1))
          ((cutoffBump S).contDiff.comp (contDiff_id.sub contDiff_const)) p
          (i := p_ord) (mod_cast le_top)
      have htr : iteratedFDeriv ℝ p_ord (fun v : EuclideanSpace ℝ (Fin n₁) ↦
            cutoffBump S (v - (cutoffLatPt S lam).1)) p.1 =
          iteratedFDeriv ℝ p_ord (cutoffBump S : EuclideanSpace ℝ (Fin n₁) → ℝ)
            (p.1 - (cutoffLatPt S lam).1) := by
        simpa [sub_eq_add_neg] using iteratedFDeriv_comp_add_right
          (f := (cutoffBump S : EuclideanSpace ℝ (Fin n₁) → ℝ)) p_ord (-(cutoffLatPt S lam).1) p.1
      refine h1.trans ?_; rw [htr]
      have hfst_norm : ‖ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n₁))
          (EuclideanSpace ℝ (Fin m₁))‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦
          (norm_fst_le v).trans_eq (one_mul _).symm
      exact (mul_le_mul (hB_p' _) (pow_le_one₀ (norm_nonneg _) hfst_norm)
        (pow_nonneg (norm_nonneg _) _) (le_max_right _ _)).trans_eq (mul_one _)
    · have heq : (fun p' : ContPart n₁ m₁ ↦
            cutoffKernel S (toContElem p' z a - cutoffLatPt S lam)) = fun _ ↦ 0 :=
        funext fun p' ↦ cutoffKernel_of_snd_ne S fun h0 ↦ hza ((cutoff_za_eq_iff S z a lam p').1 h0)
      rw [heq, iteratedFDeriv_zero_fun, norm_zero]; exact le_max_right _ _
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm_le).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by simpa [F_lat, Finset.card_product] using hS_card)
    (le_max_right _ _)

private def cutoffSuppConst {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    {q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂}
    (S : ElemQuotientSection q) : ℝ :=
  S.cSection * (S.cQuotient * (cutoffRadius S + 4) + 1) + (cutoffRadius S + 2)

private lemma one_le_cutoffSuppConst {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    {q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂}
    (S : ElemQuotientSection q) : 1 ≤ cutoffSuppConst S := by
  have h1 : 1 ≤ S.cSection := S.hC_sec; have h2 : 1 ≤ S.cQuotient := S.hC_q
  have hR : 0 ≤ cutoffRadius S := cutoffRadius_nonneg S
  have hCqR : 0 ≤ S.cQuotient * (cutoffRadius S + 4) := mul_nonneg (by linarith) (by linarith)
  have hprod : 1 ≤ S.cSection * (S.cQuotient * (cutoffRadius S + 4) + 1) :=
    one_le_mul_of_one_le_of_one_le h1 (by linarith)
  dsimp [cutoffSuppConst]; linarith

private lemma bruhatChi0_supp_weight {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    {q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂}
    (S : ElemQuotientSection q) (z : Fin r₁ → ℤ) (a : F₁) (p : ContPart n₁ m₁)
    (hp : p ∈ tsupport (fun p' : ContPart n₁ m₁ ↦ bruhatChi0 S (toContElem p' z a))) :
    elemWeight p.1 z ≤ cutoffSuppConst S *
      elemWeight (q (toContElem p z a)).1 (q (toContElem p z a)).2.2.1 := by
  rw [tsupport, Metric.mem_closure_iff] at hp
  obtain ⟨p', hp'supp, hp'dist⟩ := hp 1 zero_lt_one
  obtain ⟨lam, hlam_ne⟩ :
      ∃ lam : CutoffLat n₂ r₂ F₂, cutoffKernel S (toContElem p' z a - cutoffLatPt S lam) ≠ 0 := by
    by_contra hall; push Not at hall; exact hp'supp (by dsimp [bruhatChi0]; simp [hall])
  have hza0 : (toContElem p' z a - cutoffLatPt S lam).2.2 = (0, 0) :=
    cutoffKernel_snd_eq_of_ne_zero S hlam_ne
  have hp'_lat : ‖p'.1 - (cutoffLatPt S lam).1‖ < cutoffRadius S + 1 := by
    have hbm : cutoffBump S (p'.1 - (cutoffLatPt S lam).1) ≠ 0 := by
      rwa [cutoffKernel_of_snd_eq S hza0] at hlam_ne
    rwa [← Function.mem_support, (cutoffBump S).support_eq, Metric.mem_ball,
      dist_zero_right] at hbm
  have hpp' : ‖p.1 - p'.1‖ < 1 :=
    (norm_fst_le _).trans_lt (by simpa [dist_eq_norm] using hp'dist)
  have hp_lat : ‖p.1 - (cutoffLatPt S lam).1‖ < cutoffRadius S + 2 := by
    rw [show p.1 - (cutoffLatPt S lam).1 = (p.1 - p'.1) + (p'.1 - (cutoffLatPt S lam).1) by abel]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hloc := cutoffKernel_support_loc S (toContElem p' z a) lam hlam_ne
  have hqd := q_slice_diff S z a p p'
  have hCq0 : 0 ≤ S.cQuotient := by linarith [S.hC_q]
  have hR0 : 0 ≤ cutoffRadius S := cutoffRadius_nonneg S
  have hq_diff : ‖(q (toContElem p z a)).1 - (q (toContElem p' z a)).1‖ ≤ S.cQuotient * 2 :=
    hqd.2.trans (mul_le_mul_of_nonneg_left (by linarith [hpp'.le]) hCq0)
  have hq_disc : (q (toContElem p z a)).2.2.1 = lam.2.1 := by
    rw [congrArg Prod.fst hqd.1, congrArg Prod.fst hloc.2]
  have hz_eq : z = (cutoffLatPt S lam).2.2.1 := sub_eq_zero.1 (congrArg Prod.fst hza0)
  have hlat_w : elemWeight (cutoffLatPt S lam).1 (cutoffLatPt S lam).2.2.1 ≤
      S.cSection * elemWeight (latticePt (m₂ := m₂) lam.1 lam.2.1 lam.2.2).1 lam.2.1 := by
    have h1 := S.hSec_weight
      ((EuclideanSpace.equiv (Fin n₂) ℝ).symm (fun i ↦ (lam.1 i : ℝ)), 0) lam.2.1 lam.2.2
    rw [norm_zero, add_zero] at h1
    dsimp only [cutoffLatPt, latticePt]; rw [S.hSec_def]
    exact h1
  have hlat_q : elemWeight (latticePt (m₂ := m₂) lam.1 lam.2.1 lam.2.2).1 lam.2.1 ≤
      (S.cQuotient * (cutoffRadius S + 4) + 1) *
        elemWeight (q (toContElem p z a)).1 (q (toContElem p z a)).2.2.1 := by
    have h1 : ‖(latticePt (m₂ := m₂) lam.1 lam.2.1 lam.2.2).1‖ ≤
        ‖(q (toContElem p z a)).1‖ + S.cQuotient * (cutoffRadius S + 4) := by
      have htri1 : ‖(latticePt (m₂ := m₂) lam.1 lam.2.1 lam.2.2).1‖ ≤
          ‖(q (toContElem p' z a)).1‖ +
            ‖(q (toContElem p' z a)).1 - (latticePt (m₂ := m₂) lam.1 lam.2.1 lam.2.2).1‖ := by
        nth_rw 1 [show (latticePt (m₂ := m₂) lam.1 lam.2.1 lam.2.2).1 = (q (toContElem p' z a)).1 -
          ((q (toContElem p' z a)).1 - (latticePt (m₂ := m₂) lam.1 lam.2.1 lam.2.2).1) by abel]
        exact norm_sub_le _ _
      have htri2 : ‖(q (toContElem p' z a)).1‖ ≤
          ‖(q (toContElem p z a)).1‖ +
            ‖(q (toContElem p z a)).1 - (q (toContElem p' z a)).1‖ := by
        nth_rw 1 [show (q (toContElem p' z a)).1 = (q (toContElem p z a)).1 -
          ((q (toContElem p z a)).1 - (q (toContElem p' z a)).1) by abel]
        exact norm_sub_le _ _
      linarith [hloc.1]
    rw [hq_disc]
    have hw_ge : 1 ≤ elemWeight (q (toContElem p z a)).1 lam.2.1 := one_le_elemWeight _ _
    have hCqR : 0 ≤ S.cQuotient * (cutoffRadius S + 4) := by positivity
    have hsum0 : 0 ≤ ∑ j : Fin r₂, |(lam.2.1 j : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    change 1 + ‖(latticePt (m₂ := m₂) lam.1 lam.2.1 lam.2.2).1‖ +
        ∑ j : Fin r₂, |(lam.2.1 j : ℝ)| ≤
      (S.cQuotient * (cutoffRadius S + 4) + 1) *
        (1 + ‖(q (toContElem p z a)).1‖ + ∑ j : Fin r₂, |(lam.2.1 j : ℝ)|)
    nlinarith [norm_nonneg (q (toContElem p z a)).1]
  have hp_w : elemWeight p.1 z ≤
      elemWeight (cutoffLatPt S lam).1 (cutoffLatPt S lam).2.2.1 + (cutoffRadius S + 2) := by
    rw [hz_eq]
    have hnorm : ‖p.1‖ ≤ ‖(cutoffLatPt S lam).1‖ + (cutoffRadius S + 2) := by
      have htri := norm_add_le (cutoffLatPt S lam).1 (p.1 - (cutoffLatPt S lam).1)
      rw [add_sub_cancel] at htri; linarith [hp_lat]
    change 1 + ‖p.1‖ + ∑ i : Fin r₁, |((cutoffLatPt S lam).2.2.1 i : ℝ)| ≤
      1 + ‖(cutoffLatPt S lam).1‖ + ∑ i : Fin r₁, |((cutoffLatPt S lam).2.2.1 i : ℝ)| +
        (cutoffRadius S + 2)
    linarith
  have hq_ge1 : 1 ≤ elemWeight (q (toContElem p z a)).1 (q (toContElem p z a)).2.2.1 :=
    one_le_elemWeight _ _
  have hCsec0 : 0 ≤ S.cSection := le_trans zero_le_one S.hC_sec
  have hR2 : 0 ≤ cutoffRadius S + 2 := by positivity
  dsimp [cutoffSuppConst]; nlinarith

private lemma bruhatChi0_E_ball {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [MeasurableSpace F₁] [BorelSpace F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    {q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂}
    (S : ElemQuotientSection q) (μK : Measure q.toAddMonoidHom.ker) [μK.IsAddHaarMeasure]
    (M_χ : ℕ → ℝ)
    (hM_χ : ∀ p_ord z a (p : ContPart n₁ m₁),
      ‖iteratedFDeriv ℝ p_ord (fun p' ↦ bruhatChi0 S (toContElem p' z a)) p‖ ≤ M_χ p_ord) :
    ∃ C_K_ball : ℝ≥0∞, C_K_ball < ⊤ ∧
      ∀ (z₂ : Fin r₂ → ℤ) (a₂ : F₂) (p₂₀ : ContPart n₂ m₂),
        ∃ E_set : Set q.toAddMonoidHom.ker, MeasurableSet E_set ∧
          (μK E_set).toReal ≤
            ((2 * (S.cQuotient * (cutoffRadius S + 2) + S.cQuotient * 2) + 7) ^ n₂) *
              C_K_ball.toReal ∧
          μK E_set < ⊤ ∧
          ∀ (h : q.toAddMonoidHom.ker) (p₂ : ContPart n₂ m₂), p₂ ∈ Metric.ball p₂₀ 1 →
            (h.1 + S.sec p₂ z₂ a₂ ∈ Function.support (bruhatChi0 S) → h ∈ E_set) ∧
            (∀ j, ‖iteratedFDeriv ℝ j (fun p₂' ↦ bruhatChi0 S (h.1 + S.sec p₂' z₂ a₂)) p₂‖ ≤
              E_set.indicator (fun _ ↦ ‖S.s‖ ^ j * M_χ j) h) := by
  let _ : BorelSpace (ElemLieModel n₁ m₁ r₁ F₁) := borelSpace_elemAbelianModel n₁ m₁ r₁ F₁
  let _ : BorelSpace q.toAddMonoidHom.ker := Subtype.borelSpace _
  let _ : MeasurableAdd (ElemLieModel n₁ m₁ r₁ F₁) := ContinuousAdd.measurableAdd
  let _ : MeasurableAdd q.toAddMonoidHom.ker := ContinuousAdd.measurableAdd
  let _ := secondCountable_sub (q.toAddMonoidHom.ker : Set (ElemLieModel n₁ m₁ r₁ F₁))
  obtain ⟨C_K_ball, hCK_ball_lt, hCK_ball⟩ :=
    uniform_kernel_ball_measure_bound (ker_isClosed q) μK (cutoffRadius S + 2 + ‖S.s‖)
  refine ⟨C_K_ball, hCK_ball_lt, fun z₂ a₂ p₂₀ ↦ ?_⟩
  let x₀ := S.sec p₂₀ z₂ a₂
  have hCq0 : 0 ≤ S.cQuotient := by linarith [S.hC_q]
  have hR0 : 0 ≤ cutoffRadius S := cutoffRadius_nonneg S
  obtain ⟨S_k, hS_k, hS_card⟩ :=
    tsum_ball_count_bound (q x₀).1
      (S.cQuotient * (cutoffRadius S + 2) + S.cQuotient * 2) (by positivity)
  let F_lat : Finset (CutoffLat n₂ r₂ F₂) := S_k ×ˢ {((q x₀).2.2.1, (q x₀).2.2.2)}
  let E_set : Set q.toAddMonoidHom.ker := ⋃ lam ∈ F_lat,
    {h : q.toAddMonoidHom.ker |
      ‖h.1.1 - ((cutoffLatPt S lam).1 - x₀.1)‖ ≤ cutoffRadius S + 2 + ‖S.s‖ ∧
      h.1.2.2 = ((cutoffLatPt S lam).2.2 - x₀.2.2)}
  have hE_meas : MeasurableSet E_set := by
    refine Finset.measurableSet_biUnion _ fun lam _ ↦ ?_
    change MeasurableSet
      ({h : q.toAddMonoidHom.ker |
          ‖h.1.1 - ((cutoffLatPt S lam).1 - x₀.1)‖ ≤ cutoffRadius S + 2 + ‖S.s‖} ∩
       {h : q.toAddMonoidHom.ker | h.1.2.2 = ((cutoffLatPt S lam).2.2 - x₀.2.2)})
    refine MeasurableSet.inter ?_ ?_
    · exact (isClosed_le ((continuous_norm.comp ((continuous_fst.comp continuous_subtype_val).sub
        continuous_const))) continuous_const).measurableSet
    · let : DiscreteTopology ((Fin r₁ → ℤ) × F₁) := inferInstance
      exact (isClosed_singleton.preimage (continuous_snd.comp (continuous_snd.comp
        continuous_subtype_val))).measurableSet
  have hE_le : μK E_set ≤ (F_lat.card : ℝ≥0∞) * C_K_ball := by
    calc μK E_set
        ≤ ∑ lam ∈ F_lat, μK {h : q.toAddMonoidHom.ker |
            ‖h.1.1 - ((cutoffLatPt S lam).1 - x₀.1)‖ ≤ cutoffRadius S + 2 + ‖S.s‖ ∧
            h.1.2.2 = ((cutoffLatPt S lam).2.2 - x₀.2.2)} := measure_biUnion_finset_le _ _
      _ ≤ ∑ _lam ∈ F_lat, C_K_ball := Finset.sum_le_sum fun lam _ ↦ hCK_ball _ _
      _ = (F_lat.card : ℝ≥0∞) * C_K_ball := by simp
  have hE_lt : μK E_set < ⊤ :=
    hE_le.trans_lt (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hCK_ball_lt)
  have hE_toReal : (μK E_set).toReal ≤
      ((2 * (S.cQuotient * (cutoffRadius S + 2) + S.cQuotient * 2) + 7) ^ n₂) *
        C_K_ball.toReal := by
    have h1 : (μK E_set).toReal ≤ ((F_lat.card : ℝ≥0∞) * C_K_ball).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hCK_ball_lt).ne hE_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h1
    have hcard' : (F_lat.card : ℝ) ≤
        (2 * (S.cQuotient * (cutoffRadius S + 2) + S.cQuotient * 2) + 7) ^ n₂ := by
      simpa [F_lat, Finset.card_product] using hS_card
    exact h1.trans (mul_le_mul_of_nonneg_right hcard' ENNReal.toReal_nonneg)
  refine ⟨E_set, hE_meas, hE_toReal, hE_lt, fun h p₂ hp₂ ↦ ?_⟩
  have hmem_of_ball : ∀ p₂' ∈ Metric.ball p₂₀ 1,
      bruhatChi0 S (h.1 + S.sec p₂' z₂ a₂) ≠ 0 → h ∈ E_set := by
    intro p₂' hp₂' hne
    have h_diff_x' : ‖(S.sec p₂' z₂ a₂ - x₀).1‖ ≤ ‖S.s‖ := by
      have h1 : (S.sec p₂' z₂ a₂ - x₀).1 = (S.s (p₂' - p₂₀)).1 := by
        dsimp [x₀]; rw [S.hSec_def p₂' z₂ a₂, S.hSec_def p₂₀ z₂ a₂]
        change (S.s p₂' + S.p₀ (z₂, a₂)).1 - (S.s p₂₀ + S.p₀ (z₂, a₂)).1 = (S.s (p₂' - p₂₀)).1
        rw [Prod.fst_add, Prod.fst_add, add_sub_add_right_eq_sub, map_sub]; rfl
      rw [h1]
      exact (norm_fst_le _).trans ((S.s.le_opNorm _).trans (mul_le_of_le_one_right
        (norm_nonneg _) (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hp₂'))))
    have h_diff_za' : (S.sec p₂' z₂ a₂ - x₀).2.2 = (0, 0) := by
      dsimp [x₀]; rw [S.hSec_def p₂' z₂ a₂, S.hSec_def p₂₀ z₂ a₂]
      change S.σD (z₂, a₂) - S.σD (z₂, a₂) = (0, 0)
      rw [sub_self]; rfl
    obtain ⟨lam, hlam_ne⟩ : ∃ lam : CutoffLat n₂ r₂ F₂,
        cutoffKernel S (h.1 + S.sec p₂' z₂ a₂ - cutoffLatPt S lam) ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (by dsimp [bruhatChi0]; simp [hall])
    have hloc := cutoffKernel_support_loc S (h.1 + S.sec p₂' z₂ a₂) lam hlam_ne
    have hq_eq : q (h.1 + S.sec p₂' z₂ a₂) = toContElem p₂' z₂ a₂ := by
      rw [map_add, show q h.1 = 0 from AddMonoidHom.mem_ker.1 h.2, zero_add, S.hSec_eq]
    have hq₀_eq : q x₀ = toContElem p₂₀ z₂ a₂ := S.hSec_eq p₂₀ z₂ a₂
    have h_in_Flat : lam ∈ F_lat := by
      rw [Finset.mem_product, Finset.mem_singleton]
      refine ⟨?_, show (lam.2.1, lam.2.2) = _ by rw [← hloc.2, hq_eq, hq₀_eq]; rfl⟩
      by_contra hkS; have hgt := hS_k lam.1 hkS
      have htri : ‖(q x₀).1 - (latticePt (m₂ := m₂) lam.1 lam.2.1 lam.2.2).1‖ ≤
          ‖(q (h.1 + S.sec p₂' z₂ a₂)).1 - (q x₀).1‖ +
            ‖(q (h.1 + S.sec p₂' z₂ a₂)).1 -
              (latticePt (m₂ := m₂) lam.1 lam.2.1 lam.2.2).1‖ := by
        rw [show (q x₀).1 - (latticePt (m₂ := m₂) lam.1 lam.2.1 lam.2.2).1 =
          ((q (h.1 + S.sec p₂' z₂ a₂)).1 - (latticePt (m₂ := m₂) lam.1 lam.2.1 lam.2.2).1) -
            ((q (h.1 + S.sec p₂' z₂ a₂)).1 - (q x₀).1) by abel]
        exact (norm_sub_le _ _).trans_eq (add_comm _ _)
      have hq_dist : ‖(q (h.1 + S.sec p₂' z₂ a₂)).1 - (q x₀).1‖ ≤ S.cQuotient * 2 := by
        rw [hq_eq, hq₀_eq]
        have h1 : ‖p₂'.1 - p₂₀.1‖ ≤ 1 :=
          (norm_fst_le _).trans (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hp₂'))
        change ‖p₂'.1 - p₂₀.1‖ ≤ S.cQuotient * 2; nlinarith [S.hC_q]
      change ‖(q x₀).1 - (EuclideanSpace.equiv (Fin n₂) ℝ).symm (fun i ↦ (lam.1 i : ℝ))‖ ≤ _
        at htri
      linarith [hloc.1]
    refine Set.mem_biUnion h_in_Flat ⟨?_, ?_⟩
    · have hza0 : (h.1 + S.sec p₂' z₂ a₂ - cutoffLatPt S lam).2.2 = (0, 0) :=
        cutoffKernel_snd_eq_of_ne_zero S hlam_ne
      have hbm : cutoffBump S ((h.1 + S.sec p₂' z₂ a₂).1 - (cutoffLatPt S lam).1) ≠ 0 := by
        rwa [cutoffKernel_of_snd_eq S hza0] at hlam_ne
      rw [← Function.mem_support, (cutoffBump S).support_eq, Metric.mem_ball,
        dist_zero_right] at hbm
      have hbm' : ‖(h.1 + S.sec p₂' z₂ a₂).1 - (cutoffLatPt S lam).1‖ < cutoffRadius S + 1 := hbm
      have htri : h.1.1 - ((cutoffLatPt S lam).1 - x₀.1) =
          ((h.1 + S.sec p₂' z₂ a₂).1 - (cutoffLatPt S lam).1) - (S.sec p₂' z₂ a₂ - x₀).1 := by
        change h.1.1 - ((cutoffLatPt S lam).1 - x₀.1) =
          (h.1.1 + (S.sec p₂' z₂ a₂).1 - (cutoffLatPt S lam).1) - ((S.sec p₂' z₂ a₂).1 - x₀.1)
        abel
      rw [htri]; exact (norm_sub_le _ _).trans (by linarith [hbm'.le, h_diff_x'])
    · have hza0 : (h.1 + S.sec p₂' z₂ a₂ - cutoffLatPt S lam).2.2 = (0, 0) :=
        cutoffKernel_snd_eq_of_ne_zero S hlam_ne
      have h1 : h.1.2.2 + (S.sec p₂' z₂ a₂).2.2 = (cutoffLatPt S lam).2.2 := sub_eq_zero.1 hza0
      have h2 : (S.sec p₂' z₂ a₂).2.2 = x₀.2.2 := sub_eq_zero.1 h_diff_za'
      rw [h2] at h1; exact eq_sub_of_add_eq h1
  refine ⟨fun hsupp ↦ hmem_of_ball p₂ hp₂ (Function.mem_support.1 hsupp), fun j ↦ ?_⟩
  by_cases hh : h ∈ E_set
  · rw [Set.indicator_of_mem hh]
    let zTot := h.1.2.2.1 + (S.σD (z₂, a₂)).1
    let aTot := h.1.2.2.2 + (S.σD (z₂, a₂)).2
    let c_pt := liftElem h.1 + S.p₀ (z₂, a₂)
    have hcomp : (fun p₂' : ContPart n₂ m₂ ↦ bruhatChi0 S (h.1 + S.sec p₂' z₂ a₂)) =
        (fun w : ContPart n₁ m₁ ↦ bruhatChi0 S (toContElem (w + c_pt) zTot aTot)) ∘ S.s := by
      funext p₂'; congr 1
      nth_rw 1 [← toContElem_liftElem h.1]
      rw [S.hSec_def p₂' z₂ a₂, ← toContElem_add]; congr 1; dsimp [c_pt]; abel
    have hcd : ContDiff ℝ ∞ (fun w : ContPart n₁ m₁ ↦
        bruhatChi0 S (toContElem (w + c_pt) zTot aTot)) :=
      (bruhatChi0_slice S zTot aTot).1.comp (contDiff_id.add contDiff_const)
    rw [hcomp]
    have hder := S.s.norm_iteratedFDeriv_comp_right_le hcd p₂ (i := j) (mod_cast le_top)
    rw [iteratedFDeriv_comp_add_right (f := fun w ↦ bruhatChi0 S (toContElem w zTot aTot))
      j c_pt (S.s p₂)] at hder
    refine hder.trans ?_; rw [mul_comm (‖S.s‖ ^ j)]
    exact mul_le_mul_of_nonneg_right (hM_χ j zTot aTot (S.s p₂ + c_pt))
      (pow_nonneg (norm_nonneg _) j)
  · rw [Set.indicator_of_notMem hh]
    have hzero : (fun p₂' : ContPart n₂ m₂ ↦ bruhatChi0 S (h.1 + S.sec p₂' z₂ a₂)) =ᶠ[𝓝 p₂]
        (fun _ ↦ 0) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hp₂] with p₂' hp₂'
      by_contra hne; exact hh (hmem_of_ball p₂' hp₂' hne)
    rw [iteratedFDeriv_eq_of_eventuallyEq hzero j, iteratedFDeriv_zero_fun, norm_zero]

/-- Existence of a Bruhat cutoff and positive fiber average for any section `S`. -/
theorem exists_bruhatCutoff {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [MeasurableSpace F₁] [BorelSpace F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    (q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂)
    (hq_surj : Function.Surjective q) (S : ElemQuotientSection q)
    (μK : Measure q.toAddMonoidHom.ker) [μK.IsAddHaarMeasure] :
    Nonempty (BruhatCutoff q μK) := by
  classical
  let _ : BorelSpace (ElemLieModel n₁ m₁ r₁ F₁) := borelSpace_elemAbelianModel n₁ m₁ r₁ F₁
  let _ : BorelSpace q.toAddMonoidHom.ker := Subtype.borelSpace _
  let _ : MeasurableAdd (ElemLieModel n₁ m₁ r₁ F₁) := ContinuousAdd.measurableAdd
  let _ : MeasurableAdd q.toAddMonoidHom.ker := ContinuousAdd.measurableAdd
  let _ := secondCountable_sub (q.toAddMonoidHom.ker : Set (ElemLieModel n₁ m₁ r₁ F₁))
  let K := q.toAddMonoidHom.ker
  let χ₀ : ElemLieModel n₁ m₁ r₁ F₁ → ℝ := bruhatChi0 S
  choose M_χ hM_χ_nn hM_χ using bruhatChi0_deriv_bound S
  obtain ⟨C_K_ball, hCK_ball_lt, hχ₀_E_ball⟩ := bruhatChi0_E_ball S μK M_χ hM_χ
  let N_E : ℝ := (2 * (S.cQuotient * (cutoffRadius S + 2) + S.cQuotient * 2) + 7) ^ n₂
  let g₀ : ElemLieModel n₂ m₂ r₂ F₂ → ℝ :=
    fun y ↦ ∫ h : K, χ₀ (h.1 + Function.surjInv hq_surj y) ∂μK
  have hg₀_int : ∀ x : ElemLieModel n₁ m₁ r₁ F₁,
      Integrable (fun h : K ↦ χ₀ (h.1 + x)) μK := fun x ↦ by
    let y_x := q x
    let z₂ := y_x.2.2.1; let a₂ := y_x.2.2.2; let p₂ := liftElem y_x
    have hq_sec : q (S.sec p₂ z₂ a₂) = q x := by rw [S.hSec_eq, toContElem_liftElem]
    let h₀ : K := ⟨S.sec p₂ z₂ a₂ - x, by
      rw [AddMonoidHom.mem_ker]; change q (S.sec p₂ z₂ a₂ - x) = 0; rw [map_sub, hq_sec, sub_self]⟩
    obtain ⟨E_set, hE_meas, _, hE_lt, hE_bd⟩ := hχ₀_E_ball z₂ a₂ p₂
    have h_int_sec : Integrable (fun h : K ↦ χ₀ (h.1 + S.sec p₂ z₂ a₂)) μK := by
      have hcont : Continuous (fun h : K ↦ χ₀ (h.1 + S.sec p₂ z₂ a₂)) :=
        (bruhatChi0_continuous S).comp (continuous_subtype_val.add continuous_const)
      have h_int_const : Integrable (E_set.indicator fun _ : K ↦ M_χ 0) μK :=
        (integrable_indicator_iff hE_meas).2 (integrableOn_const hE_lt.ne)
      refine h_int_const.mono' hcont.aestronglyMeasurable (.of_forall fun h ↦ ?_)
      have h0 : |χ₀ (h.1 + S.sec p₂ z₂ a₂)| ≤ E_set.indicator (fun _ ↦ M_χ 0) h := by
        simpa [norm_iteratedFDeriv_zero] using (hE_bd h p₂ (Metric.mem_ball_self zero_lt_one)).2 0
      exact (Real.norm_eq_abs _).le.trans h0
    have heq : (fun h : K ↦ χ₀ (h.1 + x)) = fun h : K ↦ χ₀ ((-h₀ + h).1 + S.sec p₂ z₂ a₂) :=
      funext fun h ↦ by
        congr 1; change h.1 + x = (-(S.sec p₂ z₂ a₂ - x) + h.1) + S.sec p₂ z₂ a₂; abel
    rw [heq]
    exact h_int_sec.comp_add_left (-h₀)
  have hg₀_eq : ∀ x, Integrable (fun h : K ↦ χ₀ (h.1 + x)) μK ∧
      g₀ (q x) = ∫ h : K, χ₀ (h.1 + x) ∂μK := fun x ↦ by
    refine ⟨hg₀_int x, ?_⟩
    let x₀ := Function.surjInv hq_surj (q x)
    have hx₀ : q x₀ = q x := Function.surjInv_eq hq_surj (q x)
    let h₀ : K := ⟨x₀ - x, by
      rw [AddMonoidHom.mem_ker]; change q (x₀ - x) = 0; rw [map_sub, hx₀, sub_self]⟩
    have heq : (fun h : K ↦ χ₀ (h.1 + x₀)) = fun h : K ↦ χ₀ ((h₀ + h).1 + x) :=
      funext fun h ↦ by congr 1; change h.1 + x₀ = (x₀ - x + h.1) + x; abel
    change (∫ h : K, χ₀ (h.1 + x₀) ∂μK) = _; rw [heq]
    exact integral_add_left_eq_self (μ := μK) (fun h : K ↦ χ₀ (h.1 + x)) h₀
  let V₀ : Set K := {h : K | ‖h.1.1‖ < 1 ∧ h.1.2.2 = (0, 0)}
  have hV₀_open : IsOpen V₀ := by
    change IsOpen ({h : K | ‖h.1.1‖ < 1} ∩ {h : K | h.1.2.2 = (0, 0)})
    refine IsOpen.inter ?_ ?_
    · exact isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_subtype_val))
        continuous_const
    · let : DiscreteTopology ((Fin r₁ → ℤ) × F₁) := inferInstance
      exact (isOpen_discrete ({((0 : Fin r₁ → ℤ), (0 : F₁))} :
        Set ((Fin r₁ → ℤ) × F₁))).preimage
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
  have hV₀_ne : V₀.Nonempty := ⟨0, by
    change ‖(0 : EuclideanSpace ℝ (Fin n₁))‖ < 1 ∧ ((0 : Fin r₁ → ℤ), (0 : F₁)) = (0, 0)
    simp⟩
  obtain ⟨C_V₀, hCV₀_lt, hCV₀⟩ := uniform_kernel_ball_measure_bound (ker_isClosed q) μK 1
  have hV₀_lt_top : μK V₀ < ⊤ := by
    have hsub : V₀ ⊆ {h : K | ‖h.1.1 - 0‖ ≤ 1 ∧ h.1.2.2 = (0, 0)} := fun h hh ↦ by
      simpa [V₀] using ⟨hh.1.le, hh.2⟩
    exact (measure_mono hsub).trans_lt ((hCV₀ 0 (0, 0)).trans_lt hCV₀_lt)
  have hV₀_pos : 0 < μK V₀ := hV₀_open.measure_pos μK hV₀_ne
  let c₀ : ℝ := (μK V₀).toReal
  have hc₀_pos : 0 < c₀ := ENNReal.toReal_pos hV₀_pos.ne' hV₀_lt_top.ne
  have hg₀_ge : ∀ y, c₀ ≤ g₀ y := fun y ↦ by
    obtain ⟨k₂, z₂, a₂, θ, hθ_eq, hnorm1, hnorm2⟩ := exists_latticePt_close y
    let lam : CutoffLat n₂ r₂ F₂ := (k₂, z₂, a₂)
    let p_diff : ContPart n₂ m₂ := (y.1 - (latticePt (m₂ := m₂) k₂ z₂ a₂).1, θ)
    let x_y : ElemLieModel n₁ m₁ r₁ F₁ := S.sec p_diff 0 0 + cutoffLatPt S lam
    have hqx : q x_y = y := by
      dsimp [x_y, cutoffLatPt]; rw [map_add, S.hSec_eq, S.hSec_eq]
      change toContElem p_diff 0 0 + latticePt (m₂ := m₂) k₂ z₂ a₂ = y
      rw [hθ_eq, sub_add_cancel]
    rw [← hqx, (hg₀_eq x_y).2]
    have h_ind_le : ∀ h : K, V₀.indicator (fun _ ↦ (1 : ℝ)) h ≤ χ₀ (h.1 + x_y) := fun h ↦ by
      by_cases hh : h ∈ V₀
      · rw [Set.indicator_of_mem hh]
        have h_one : cutoffKernel S (h.1 + x_y - cutoffLatPt S lam) = 1 := by
          have hza0 : (h.1 + x_y - cutoffLatPt S lam).2.2 = (0, 0) := by
            dsimp [x_y]; rw [← add_assoc, add_sub_cancel_right, S.hSec_zero]
            exact Prod.ext
              (by change h.1.2.2.1 + 0 = 0; rw [add_zero]; exact congrArg Prod.fst hh.2)
              (by change h.1.2.2.2 + 0 = 0; rw [add_zero]; exact congrArg Prod.snd hh.2)
          have hnorm_in : ‖(h.1 + x_y - cutoffLatPt S lam).1‖ ≤ cutoffRadius S := by
            have h1 : (h.1 + x_y - cutoffLatPt S lam).1 = h.1.1 + (S.s p_diff).1 := by
              dsimp [x_y]; rw [← add_assoc, add_sub_cancel_right, S.hSec_zero]; rfl
            have hpdiff : ‖p_diff‖ ≤ Real.sqrt n₂ + Real.sqrt m₂ :=
              max_le (hnorm1.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
                (hnorm2.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _)))
            have hs : ‖(S.s p_diff).1‖ ≤ ‖S.s‖ * (Real.sqrt n₂ + Real.sqrt m₂) :=
              (norm_fst_le _).trans ((S.s.le_opNorm _).trans
                (mul_le_mul_of_nonneg_left hpdiff (norm_nonneg _)))
            rw [h1]
            exact (norm_add_le _ _).trans (by
              have : 0 ≤ ‖S.s‖ := norm_nonneg _; dsimp [cutoffRadius]; linarith [hh.1])
          rw [cutoffKernel_of_snd_eq S hza0]
          exact (cutoffBump S).one_of_mem_closedBall (by
            rw [Metric.mem_closedBall, dist_zero_right]; exact hnorm_in)
        refine h_one.symm.trans_le ?_
        obtain ⟨_, F_h, _, hx_mem, hzero_h⟩ := bruhatChi0_fin_open S (h.1 + x_y)
        have hsum_eq : bruhatChi0 S (h.1 + x_y) =
            ∑ lam' ∈ insert lam F_h, cutoffKernel S (h.1 + x_y - cutoffLatPt S lam') :=
          tsum_eq_sum fun lam' hlam' ↦
            hzero_h lam' (fun hmem ↦ hlam' (Finset.mem_insert_of_mem hmem)) _ hx_mem
        change _ ≤ bruhatChi0 S (h.1 + x_y)
        rw [hsum_eq]
        exact Finset.single_le_sum (f := fun lam' ↦ cutoffKernel S (h.1 + x_y - cutoffLatPt S lam'))
          (fun lam' _ ↦ cutoffKernel_nonneg S _) (Finset.mem_insert_self lam F_h)
      · rw [Set.indicator_of_notMem hh]; exact bruhatChi0_nonneg S _
    have h_int_ind : Integrable (V₀.indicator (fun _ ↦ (1 : ℝ))) μK :=
      (integrable_indicator_iff hV₀_open.measurableSet).2 (integrableOn_const hV₀_lt_top.ne)
    calc c₀ = ∫ h : K, V₀.indicator (fun _ ↦ (1 : ℝ)) h ∂μK := by
          rw [integral_indicator hV₀_open.measurableSet, setIntegral_const, smul_eq_mul, mul_one,
            Measure.real_def]
      _ ≤ ∫ h : K, χ₀ (h.1 + x_y) ∂μK := integral_mono h_int_ind (hg₀_eq x_y).1 h_ind_le
  have hg₀_taylor : ∀ (z₂ : Fin r₂ → ℤ) (a₂ : F₂),
      ContDiff ℝ ∞ (fun p₂ : ContPart n₂ m₂ ↦ g₀ (toContElem p₂ z₂ a₂)) ∧
      ∀ (j : ℕ) (p₂ : ContPart n₂ m₂),
        iteratedFDeriv ℝ j (fun p₂' ↦ g₀ (toContElem p₂' z₂ a₂)) p₂ =
          ∫ h : K, iteratedFDeriv ℝ j (fun p₂' ↦ χ₀ (h.1 + S.sec p₂' z₂ a₂)) p₂ ∂μK := by
    intro z₂ a₂
    have hEq : (fun p₂' : ContPart n₂ m₂ ↦ g₀ (toContElem p₂' z₂ a₂)) =
        fun p₂' ↦ ∫ h : K, χ₀ (h.1 + S.sec p₂' z₂ a₂) ∂μK := funext fun p₂' ↦ by
      rw [← S.hSec_eq p₂' z₂ a₂, (hg₀_eq _).2]
    rw [hEq]
    have hTaylor : ∀ p₂₀ : ContPart n₂ m₂,
        HasFTaylorSeriesUpToOn (∞ : ℕ∞ω)
          (fun p₂' : ContPart n₂ m₂ ↦ ∫ h : K, χ₀ (h.1 + S.sec p₂' z₂ a₂) ∂μK)
          (fun p₂' j ↦ ∫ h : K,
            iteratedFDeriv ℝ j (fun p₂'' ↦ χ₀ (h.1 + S.sec p₂'' z₂ a₂)) p₂' ∂μK)
          (Metric.ball p₂₀ 1) := fun p₂₀ ↦ by
      obtain ⟨E_set, hE_meas, _, hE_lt, hE_bd⟩ := hχ₀_E_ball z₂ a₂ p₂₀
      let bound : ℕ → K → ℝ := fun j h ↦ E_set.indicator (fun _ ↦ ‖S.s‖ ^ j * M_χ j) h
      refine hasFTaylorSeriesUpToOn_integral_of_le_bound (bound := bound)
        Metric.isOpen_ball ?_ ?_ ?_ ?_
      · intro p₂ _ j _
        exact (continuous_iteratedFDeriv_fiber S K χ₀ (fun z a ↦ (bruhatChi0_slice S z a).1)
          z₂ a₂ j p₂).aestronglyMeasurable
      · exact ae_of_all μK fun h p₂ hp₂ j _ ↦ (hE_bd h p₂ hp₂).2 j
      · exact fun j _ ↦ (integrable_indicator_iff hE_meas).2 (integrableOn_const hE_lt.ne)
      · refine ae_of_all μK fun h ↦ ?_
        let zTot := h.1.2.2.1 + (S.σD (z₂, a₂)).1
        let aTot := h.1.2.2.2 + (S.σD (z₂, a₂)).2
        let c_pt := liftElem h.1 + S.p₀ (z₂, a₂)
        have hcomp : (fun p₂' : ContPart n₂ m₂ ↦ χ₀ (h.1 + S.sec p₂' z₂ a₂)) =
            (fun w : ContPart n₁ m₁ ↦ χ₀ (toContElem (w + c_pt) zTot aTot)) ∘ S.s := by
          funext p₂'; congr 1
          nth_rw 1 [← toContElem_liftElem h.1]
          rw [S.hSec_def p₂' z₂ a₂, ← toContElem_add]; congr 1; dsimp [c_pt]; abel
        have hcd : ContDiff ℝ ∞ (fun w : ContPart n₂ m₂ ↦ χ₀ (h.1 + S.sec w z₂ a₂)) := by
          rw [hcomp]
          exact ((bruhatChi0_slice S zTot aTot).1.comp (contDiff_id.add contDiff_const)).comp
            S.s.contDiff
        exact (hcd.ftaylorSeries (𝕜 := ℝ)).hasFTaylorSeriesUpToOn (Metric.ball p₂₀ 1)
    refine ⟨contDiff_iff_contDiffAt.2 fun p₂₀ ↦
        ((hTaylor p₂₀).contDiffOn.contDiffAt (Metric.ball_mem_nhds p₂₀ zero_lt_one)).of_le
          (mod_cast le_top),
      fun j p₂ ↦ ?_⟩
    have hft := (hTaylor p₂).eq_iteratedFDerivWithin_of_uniqueDiffOn (m := j) (mod_cast le_top)
      Metric.isOpen_ball.uniqueDiffOn (Metric.mem_ball_self zero_lt_one)
    rw [iteratedFDerivWithin_of_isOpen j Metric.isOpen_ball
      (Metric.mem_ball_self zero_lt_one)] at hft
    exact hft.symm
  let M_g : ℕ → ℝ := fun j ↦ N_E * C_K_ball.toReal * (‖S.s‖ ^ j * M_χ j)
  have hM_g_nn : ∀ j, 0 ≤ M_g j := fun j ↦ by
    have hCq0 : 0 ≤ S.cQuotient := by linarith [S.hC_q]
    have hR0 : 0 ≤ cutoffRadius S := cutoffRadius_nonneg S
    have hN_E : 0 ≤ N_E := pow_nonneg (by positivity) _
    have hMK := ENNReal.toReal_nonneg (a := C_K_ball)
    have hs : 0 ≤ ‖S.s‖ ^ j := pow_nonneg (norm_nonneg _) j
    have hM := hM_χ_nn j
    exact mul_nonneg (mul_nonneg hN_E hMK) (mul_nonneg hs hM)
  have hg₀_deriv : ∀ j z₂ a₂ (p₂ : ContPart n₂ m₂),
      ‖iteratedFDeriv ℝ j (fun p₂' ↦ g₀ (toContElem p₂' z₂ a₂)) p₂‖ ≤ M_g j := by
    intro j z₂ a₂ p₂
    rw [(hg₀_taylor z₂ a₂).2 j p₂]
    obtain ⟨E_set, hE_meas, hE_toReal, hE_lt, hE_bd⟩ := hχ₀_E_ball z₂ a₂ p₂
    have h_int_E : Integrable (E_set.indicator fun _ : K ↦ ‖S.s‖ ^ j * M_χ j) μK :=
      (integrable_indicator_iff hE_meas).2 (integrableOn_const hE_lt.ne)
    have h_int_fib : Integrable
        (fun h : K ↦ ‖iteratedFDeriv ℝ j (fun p₂' ↦ χ₀ (h.1 + S.sec p₂' z₂ a₂)) p₂‖) μK := by
      have hcont : Continuous
          (fun h : K ↦ ‖iteratedFDeriv ℝ j (fun p₂' ↦ χ₀ (h.1 + S.sec p₂' z₂ a₂)) p₂‖) :=
        continuous_norm.comp
          (continuous_iteratedFDeriv_fiber S K χ₀ (fun z a ↦ (bruhatChi0_slice S z a).1)
            z₂ a₂ j p₂)
      refine h_int_E.mono' hcont.aestronglyMeasurable (.of_forall fun h ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (hE_bd h p₂ (Metric.mem_ball_self zero_lt_one)).2 j
    have h_mono : (∫ h : K, ‖iteratedFDeriv ℝ j (fun p₂' ↦ χ₀ (h.1 + S.sec p₂' z₂ a₂)) p₂‖ ∂μK) ≤
        ∫ h : K, E_set.indicator (fun _ ↦ ‖S.s‖ ^ j * M_χ j) h ∂μK :=
      integral_mono h_int_fib h_int_E fun h ↦ (hE_bd h p₂ (Metric.mem_ball_self zero_lt_one)).2 j
    calc ‖∫ h : K, iteratedFDeriv ℝ j (fun p₂' ↦ χ₀ (h.1 + S.sec p₂' z₂ a₂)) p₂ ∂μK‖
        ≤ ∫ h : K, ‖iteratedFDeriv ℝ j (fun p₂' ↦ χ₀ (h.1 + S.sec p₂' z₂ a₂)) p₂‖ ∂μK :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ h : K, E_set.indicator (fun _ ↦ ‖S.s‖ ^ j * M_χ j) h ∂μK := h_mono
      _ = (μK E_set).toReal * (‖S.s‖ ^ j * M_χ j) := by
          rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, Measure.real_def]
      _ ≤ (N_E * C_K_ball.toReal) * (‖S.s‖ ^ j * M_χ j) :=
          mul_le_mul_of_nonneg_right hE_toReal
            (mul_nonneg (pow_nonneg (norm_nonneg _) j) (hM_χ_nn j))
      _ = M_g j := rfl
  exact ⟨{
    χ₀ := χ₀, g₀ := g₀, cSupp := cutoffSuppConst S, hC_supp := one_le_cutoffSuppConst S,
    c₀ := c₀, hc₀ := hc₀_pos, mCutoff := M_χ, hM_χ_nn := hM_χ_nn, mAvg := M_g, hM_g_nn := hM_g_nn,
    hχ₀_slice := fun z a ↦ (bruhatChi0_slice S z a).1, hχ₀_deriv := hM_χ,
    hχ₀_supp := bruhatChi0_supp_weight S, hg₀_eq := hg₀_eq, hg₀_ge := hg₀_ge,
    hg₀_slice := fun z₂ a₂ ↦ (hg₀_taylor z₂ a₂).1, hg₀_deriv := hg₀_deriv }⟩

end Surjectivity

end SchwartzBruhat
