/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Riemannian.NashGuntherOps

/-!
# Quantitative Sobolev and Top-Order Estimates for Günther's Operators

This file proves the quadratic growth, Lipschitz, distributional coherence, compact-support
Sobolev lifting, and `s`-independent top-order `L²` difference-quotient estimates for the
Günther operators `guntherPhi` and `guntherR`.

## Main declarations

* `exists_memSobolev_all_of_tsupport_subset_closedBall`: lifts a smooth real function supported in
  `closedBall 0 1` simultaneously into every `H^k(E, ℂ)` with a quantitative `H^{k0}` bound.
* `toDistr_guntherPhi_congr` and `toDistr_guntherR_congr`: distributional invariance across orders.
* `exists_guntherPhi_lip` and `exists_guntherR_lip`: quadratic bounds and Lipschitz estimates.
* `exists_topNorm_diffQuotH_guntherPhi_le` and `exists_topNorm_diffQuotH_guntherR_le`:
  order-independent top-order `L²` difference-quotient estimates for the `C^∞` bootstrap.
* `ae_bounds_of_s0_bound`: uniform a.e. `L^∞` bounds on `v, ∂v, Δv, ∂²v` inherited from `H^{s0}`.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Filter Module Topology ContinuousLinearMap TemperedDistribution
open scoped ENNReal SchwartzMap BesselPotentialSpace FourierTransform LineDeriv Laplacian
open scoped Real ContDiff

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem toDistr_copy' {s t : ℝ} (f : H^{s}(E, ℂ)) (h : s = t) :
    (f.copy t h).toDistr = f.toDistr := by
  subst h; exact BesselPotentialSpace.toDistr_copy f rfl

private theorem norm_copy' {s t : ℝ} (f : H^{s}(E, ℂ)) (h : s = t) :
    ‖f.copy t h‖ = ‖f‖ := by
  subst h; congr 1; exact BesselPotentialSpace.ext (toDistr_copy' f rfl)

private theorem copy_sub' {s t : ℝ} (f g : H^{s}(E, ℂ)) (h : s = t) :
    (f - g).copy t h = f.copy t h - g.copy t h :=
  BesselPotentialSpace.ext (by simp [toDistr_copy'])

private theorem toDistr_sum_H {ι : Type*} {s : ℝ} (t : Finset ι) (f : ι → H^{s}(E, ℂ)) :
    (∑ i ∈ t, f i).toDistr = ∑ i ∈ t, (f i).toDistr := by
  classical
  induction t using Finset.induction with
  | empty => simp [BesselPotentialSpace.toDistr_zero]
  | @insert a t ha ih => simp [Finset.sum_insert ha, BesselPotentialSpace.toDistr_add, ih]

private theorem lp_eq_of_toDistr_eq {f g : Lp ℂ 2 (volume : Measure E)}
    (h : (f : 𝓢'(E, ℂ)) = (g : 𝓢'(E, ℂ))) : f = g := by
  have h' : (BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).symm f =
      (BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).symm g :=
    BesselPotentialSpace.ext (by
      simpa [BesselPotentialSpace.toDistr_toLpₗᵢ_zero_symm_apply] using h)
  exact (BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).symm.injective h'

private theorem toLpZeroH_zero (u : H^{0}(E, ℂ)) : toLpZeroH le_rfl u = u.toLp := by
  refine lp_eq_of_toDistr_eq ?_
  rw [toDistr_toLpZeroH]
  simp

private theorem toLpZeroH_eq_inc_toLp {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E, ℂ)) :
    toLpZeroH hs u = (BesselPotentialSpace.inclusion hs u).toLp := by
  rw [← toLpZeroH_zero]
  exact toLpZeroH_eq_of_toDistr_eq hs le_rfl (by simp)

private theorem topNorm_copy_nat {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) {k m : ℕ}
    (hkm : k = m) (w : H^{(k : ℝ)}(E, ℂ)) :
    topNorm b m (w.copy (m : ℝ) (by rw [hkm])) = topNorm b k w := by
  subst hkm; congr 1; exact BesselPotentialSpace.ext (toDistr_copy' w rfl)

private theorem norm_mulH_sub_le {s : ℝ} (hs : Module.finrank ℝ E < 2 * s)
    {C : ℝ} (hC : ∀ u v : H^{s}(E, ℂ), ‖mulH hs u v‖ ≤ C * ‖u‖ * ‖v‖)
    (a b a' b' : H^{s}(E, ℂ)) :
    ‖mulH hs a b - mulH hs a' b'‖ ≤ C * ‖a - a'‖ * ‖b‖ + C * ‖a'‖ * ‖b - b'‖ := by
  have heq : mulH hs a b - mulH hs a' b' = mulH hs (a - a') b + mulH hs a' (b - b') := by
    rw [mulH_sub_left, mulH_sub_right]; abel
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add (hC _ _) (hC _ _))

private theorem diffQuotH_laplacianH {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    (s τ : ℝ) (e : E) (u : H^{s}(E, ℂ)) :
    diffQuotH (s - 2) τ e (laplacianH s u) = laplacianH s (diffQuotH s τ e u) := by
  refine BesselPotentialSpace.ext ?_
  simp only [toDistr_diffQuotH, toDistr_laplacianH, TemperedDistribution.laplacian_eq_sum b,
    map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 := congrArg BesselPotentialSpace.toDistr (diffQuotH_lineDerivH s τ e (b i) u)
  have h2 := congrArg BesselPotentialSpace.toDistr
    (diffQuotH_lineDerivH (s - 1) τ e (b i) (lineDerivH s (b i) u))
  simp only [toDistr_diffQuotH, toDistr_lineDerivH] at h1 h2
  rw [← h2, ← h1]

private theorem norm_lineDerivH_basis_le {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    (s : ℝ) (i : Fin n) (u : H^{s}(E, ℂ)) :
    ‖lineDerivH s (b i) u‖ ≤ 2 * π * ‖u‖ := by
  simpa [b.orthonormal.1 i] using norm_lineDerivH_le s (b i) u

/-- Lift a smooth real function supported in `closedBall 0 1` simultaneously into every `H^k(E, ℂ)`
with real distributions, coherent `toDistr`, `L²` representatives, and a quantitative `H^{k0}` norm
bound. -/
theorem exists_memSobolev_all_of_tsupport_subset_closedBall (k0 : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : E → ℝ) (_hh : ContDiff ℝ ∞ h)
      (_hsupp : tsupport h ⊆ Metric.closedBall 0 1) (M : ℝ) (_hM : 0 ≤ M)
      (_hbd : ∀ j ≤ k0, ∀ x, ‖iteratedFDeriv ℝ j h x‖ ≤ M),
      ∃ u : ∀ k : ℕ, H^{(k : ℝ)}(E, ℂ),
        (∀ k, (BesselPotentialSpace.inclusion (Nat.cast_nonneg k) (u k)).toLp =ᵐ[volume]
          fun x ↦ (h x : ℂ)) ∧
        (∀ k₁ k₂, (u k₁).toDistr = (u k₂).toDistr) ∧
        (∀ k, IsRealDistr (u k).toDistr) ∧
        ‖u k0‖ ≤ C * M := by
  obtain ⟨Ck0, hCk0, hbound0⟩ := exists_norm_H_le_of_tsupport_subset_closedBall (E := E) k0
  refine ⟨Ck0, hCk0, fun h hh hsupp M hM hbd ↦ ?_⟩
  let hc : E → ℂ := fun x ↦ (h x : ℂ)
  have hhc : ContDiff ℝ ∞ hc := Complex.ofRealCLM.contDiff.comp hh
  have hsuppc : tsupport hc ⊆ Metric.closedBall 0 1 := by
    have hEq : Function.support hc = Function.support h := by
      ext x; simp [hc, Function.mem_support]
    simpa [tsupport, hEq] using hsupp
  have hnorm_ifd : ∀ (j : ℕ) (x : E), ‖iteratedFDeriv ℝ j hc x‖ = ‖iteratedFDeriv ℝ j h x‖ :=
    fun j x ↦ Complex.ofRealLI.norm_iteratedFDeriv_comp_left (hh.contDiffAt (n := ∞)) (by simp)
  have hall_k : ∀ k : ℕ, ∃ u : H^{(k : ℝ)}(E, ℂ),
      (BesselPotentialSpace.inclusion (Nat.cast_nonneg k) u).toLp =ᵐ[volume] hc ∧
      (k = k0 → ‖u‖ ≤ Ck0 * M) := by
    intro k
    by_cases hk : k = k0
    · subst hk
      obtain ⟨u, hae, hnorm⟩ := hbound0 hc hhc hsuppc M hM (fun j hj x ↦ by
        rw [hnorm_ifd]; exact hbd j hj x)
      exact ⟨u, hae, fun _ ↦ hnorm⟩
    · obtain ⟨Ck, _, hbk⟩ := exists_norm_H_le_of_tsupport_subset_closedBall (E := E) k
      have hbdd_j : ∀ j : ℕ, ∃ Bj : ℝ, 0 ≤ Bj ∧ ∀ x : E, ‖iteratedFDeriv ℝ j hc x‖ ≤ Bj := by
        intro j
        have hcont : Continuous (fun x : E ↦ ‖iteratedFDeriv ℝ j hc x‖) :=
          (hhc.continuous_iteratedFDeriv (m := j) (by simp)).norm
        obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
          hcont.continuousOn
        refine ⟨max B 0, le_max_right B 0, fun x ↦ ?_⟩
        by_cases hx : x ∈ Metric.closedBall (0 : E) 1
        · exact (le_of_eq (Real.norm_of_nonneg (norm_nonneg _)).symm).trans
            ((hB x hx).trans (le_max_left B 0))
        · have hx' : x ∉ tsupport (iteratedFDeriv ℝ j hc) := fun hmem ↦
            hx (hsuppc (tsupport_iteratedFDeriv_subset j hmem))
          rw [image_eq_zero_of_notMem_tsupport hx', norm_zero]
          exact le_max_right B 0
      choose Bj hBj_nn hBj_le using hbdd_j
      let Mk : ℝ := ∑ j ∈ Finset.range (k + 1), Bj j
      obtain ⟨u, hae, _⟩ := hbk hc hhc hsuppc Mk (Finset.sum_nonneg fun j _ ↦ hBj_nn j)
        (fun j hj x ↦ (hBj_le j x).trans (Finset.single_le_sum (fun m _ ↦ hBj_nn m)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))))
      exact ⟨u, hae, fun hEq ↦ absurd hEq hk⟩
  choose u huae hunorm using hall_k
  refine ⟨u, huae, ?_, ?_, hunorm k0 rfl⟩
  · intro k₁ k₂
    rw [← toDistr_toLpZeroH (Nat.cast_nonneg k₁), ← toDistr_toLpZeroH (Nat.cast_nonneg k₂),
      toLpZeroH_eq_inc_toLp, toLpZeroH_eq_inc_toLp]
    congr 1
    exact Lp.ext ((huae k₁).trans (huae k₂).symm)
  · intro k
    rw [← toDistr_toLpZeroH (Nat.cast_nonneg k), toLpZeroH_eq_inc_toLp,
      isRealDistr_toTemperedDistribution_iff]
    filter_upwards [huae k] with x hx
    rw [hx]; simp [hc]

end Helpers

/-! ### Section 1: Coherence, Bounds, and Lipschitz Estimates for `guntherPhi` & `guntherR` -/

section GuntherLipschitz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Distributional invariance of `guntherPhi` across Sobolev orders. -/
theorem toDistr_guntherPhi_congr {n q : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) {r s : ℝ}
    (hr : Module.finrank ℝ E + 4 < 2 * r) (hs : Module.finrank ℝ E + 4 < 2 * s) (j : Fin n)
    {u : Fin q → H^{r}(E, ℂ)} {w : Fin q → H^{s}(E, ℂ)}
    (huw : ∀ a, (u a).toDistr = (w a).toDistr) :
    (guntherPhi b hr j u).toDistr = (guntherPhi b hs j w).toDistr := by
  rw [guntherPhi_def, guntherPhi_def]
  rw [toDistr_copy', toDistr_copy', toDistr_besselNegTwoH, toDistr_besselNegTwoH]
  congr 1
  rw [BesselPotentialSpace.toDistr_smul, BesselPotentialSpace.toDistr_smul,
    toDistr_sum_H, toDistr_sum_H]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ toDistr_mulH_congr _ _ ?_ ?_
  · simp [huw a]
  · simp [huw a]

/-- Distributional invariance of `guntherR` across Sobolev orders. -/
theorem toDistr_guntherR_congr {n q : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) {r s : ℝ}
    (hr : Module.finrank ℝ E + 4 < 2 * r) (hs : Module.finrank ℝ E + 4 < 2 * s) (i j : Fin n)
    {u : Fin q → H^{r}(E, ℂ)} {w : Fin q → H^{s}(E, ℂ)}
    (huw : ∀ a, (u a).toDistr = (w a).toDistr) :
    (guntherR b hr i j u).toDistr = (guntherR b hs i j w).toDistr := by
  rw [guntherR_def, guntherR_def]
  rw [toDistr_copy', toDistr_copy', toDistr_besselNegTwoH, toDistr_besselNegTwoH]
  congr 1
  rw [toDistr_sum_H, toDistr_sum_H]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [BesselPotentialSpace.toDistr_sub, BesselPotentialSpace.toDistr_add,
    BesselPotentialSpace.toDistr_smul, toDistr_sum_H]
  congr 1
  · congr 1
    · exact toDistr_mulH_congr _ _ (by simp [huw a]) (by simp [huw a])
    · congr 1; exact toDistr_mulH_congr _ _ (by simp [huw a]) (by simp [toDistr_copy', huw a])
  · congr 1
    refine Finset.sum_congr rfl fun k _ ↦
      toDistr_mulH_congr _ _ (by simp [toDistr_copy', huw a]) (by simp [toDistr_copy', huw a])

/-- Quadratic growth and Lipschitz estimate for `guntherPhi` on `H^s(E, ℂ)^q`. -/
theorem exists_guntherPhi_lip {n q : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) {s : ℝ}
    (hs : Module.finrank ℝ E + 4 < 2 * s) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ (j : Fin n) (δ : ℝ), 0 ≤ δ → ∀ v : Fin q → H^{s}(E, ℂ),
        (∀ a, ‖v a‖ ≤ δ) → ‖guntherPhi b hs j v‖ ≤ K * δ ^ 2) ∧
      (∀ (j : Fin n) (δ d : ℝ), 0 ≤ δ → 0 ≤ d → ∀ u w : Fin q → H^{s}(E, ℂ),
        (∀ a, ‖u a‖ ≤ δ) → (∀ a, ‖w a‖ ≤ δ) → (∀ a, ‖u a - w a‖ ≤ d) →
          ‖guntherPhi b hs j u - guntherPhi b hs j w‖ ≤ K * δ * d) := by
  obtain ⟨Cm, hCm, hmul⟩ := exists_norm_mulH_le (E := E)
    (by linarith : Module.finrank ℝ E < 2 * (s - 2))
  have hpi : 0 < 2 * π := by positivity
  have hcoeff_norm : ‖(-((((2 * π) ^ 2)⁻¹ : ℝ) : ℂ))‖ = ((2 * π) ^ 2)⁻¹ := by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hderiv1 : ∀ (j : Fin n) (z : H^{s}(E, ℂ)),
      ‖BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1) (lineDerivH s (b j) z)‖ ≤
        2 * π * ‖z‖ := fun j z ↦
    (BesselPotentialSpace.norm_inclusion_apply_le _ _).trans (norm_lineDerivH_basis_le b s j z)
  refine ⟨2 * (q : ℝ) * Cm * (2 * π), by positivity, ?_, ?_⟩
  · intro j δ hδ v hv
    rw [guntherPhi_def]
    rw [norm_copy', norm_besselNegTwoH, norm_smul, hcoeff_norm]
    have hsum : ‖∑ a : Fin q, mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2))
        (laplacianH s (v a))
        (BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1)
          (lineDerivH s (b j) (v a)))‖ ≤ (q : ℝ) * (Cm * ((2 * π) ^ 2 * δ) * (2 * π * δ)) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ a : Fin q,
          ‖mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2)) (laplacianH s (v a))
            (BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1)
              (lineDerivH s (b j) (v a)))‖ ≤ Cm * ((2 * π) ^ 2 * δ) * (2 * π * δ) := fun a ↦ by
        refine (hmul _ _).trans ?_
        have h1 : ‖laplacianH s (v a)‖ ≤ (2 * π) ^ 2 * δ :=
          (norm_laplacianH_le s (v a)).trans (mul_le_mul_of_nonneg_left (hv a) (by positivity))
        have h2 : ‖BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1)
            (lineDerivH s (b j) (v a))‖ ≤ 2 * π * δ :=
          (hderiv1 j (v a)).trans (mul_le_mul_of_nonneg_left (hv a) hpi.le)
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hCm) h2 (norm_nonneg _) (by positivity)
      exact (Finset.sum_le_sum fun a _ ↦ hterm a).trans (by simp)
    refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
    have h2pi_ne : (2 * π : ℝ) ^ 2 ≠ 0 := by positivity
    have heq : ((2 * π) ^ 2)⁻¹ * ((q : ℝ) * (Cm * ((2 * π) ^ 2 * δ) * (2 * π * δ))) =
        (q : ℝ) * Cm * (2 * π) * δ ^ 2 := by field_simp [h2pi_ne]
    rw [heq]
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) q) hCm) hpi.le)
      (sq_nonneg δ)]
  · intro j δ d hδ hd u w hu hw huw
    rw [guntherPhi_def, guntherPhi_def]
    rw [← copy_sub', norm_copy', ← map_sub, norm_besselNegTwoH, ← smul_sub, norm_smul,
      hcoeff_norm, ← Finset.sum_sub_distrib]
    have hsum : ‖∑ a : Fin q,
        (mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2)) (laplacianH s (u a))
          (BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1)
            (lineDerivH s (b j) (u a))) -
         mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2)) (laplacianH s (w a))
          (BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1)
            (lineDerivH s (b j) (w a))))‖ ≤
        (q : ℝ) * (2 * Cm * ((2 * π) ^ 2 * d) * (2 * π * δ)) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ a : Fin q,
          ‖mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2)) (laplacianH s (u a))
            (BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1)
              (lineDerivH s (b j) (u a))) -
           mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2)) (laplacianH s (w a))
            (BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1)
              (lineDerivH s (b j) (w a)))‖ ≤
            2 * Cm * ((2 * π) ^ 2 * d) * (2 * π * δ) := fun a ↦ by
        refine (norm_mulH_sub_le _ hmul _ _ _ _).trans ?_
        have h1 : ‖laplacianH s (u a) - laplacianH s (w a)‖ ≤ (2 * π) ^ 2 * d := by
          rw [← map_sub]
          exact (norm_laplacianH_le s _).trans (mul_le_mul_of_nonneg_left (huw a) (by positivity))
        have h2 : ‖BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1)
            (lineDerivH s (b j) (u a))‖ ≤ 2 * π * δ :=
          (hderiv1 j (u a)).trans (mul_le_mul_of_nonneg_left (hu a) hpi.le)
        have h3 : ‖laplacianH s (w a)‖ ≤ (2 * π) ^ 2 * δ :=
          (norm_laplacianH_le s (w a)).trans (mul_le_mul_of_nonneg_left (hw a) (by positivity))
        have h4 : ‖BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1)
            (lineDerivH s (b j) (u a)) -
            BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1)
              (lineDerivH s (b j) (w a))‖ ≤ 2 * π * d := by
          rw [← map_sub, ← map_sub]
          exact (hderiv1 j _).trans (mul_le_mul_of_nonneg_left (huw a) hpi.le)
        have hA := mul_le_mul (mul_le_mul_of_nonneg_left h1 hCm) h2 (norm_nonneg _) (by positivity)
        have hB := mul_le_mul (mul_le_mul_of_nonneg_left h3 hCm) h4 (norm_nonneg _) (by positivity)
        linarith
      exact (Finset.sum_le_sum fun a _ ↦ hterm a).trans (by simp)
    refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
    have h2pi_ne : (2 * π : ℝ) ^ 2 ≠ 0 := by positivity
    have heq : ((2 * π) ^ 2)⁻¹ * ((q : ℝ) * (2 * Cm * ((2 * π) ^ 2 * d) * (2 * π * δ))) =
        2 * (q : ℝ) * Cm * (2 * π) * δ * d := by field_simp [h2pi_ne]
    exact le_of_eq heq

/-- Quadratic growth and Lipschitz estimate for `guntherR` on `H^s(E, ℂ)^q`. -/
theorem exists_guntherR_lip {n q : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) {s : ℝ}
    (hs : Module.finrank ℝ E + 4 < 2 * s) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ (i j : Fin n) (δ : ℝ), 0 ≤ δ → ∀ v : Fin q → H^{s}(E, ℂ),
        (∀ a, ‖v a‖ ≤ δ) → ‖guntherR b hs i j v‖ ≤ K * δ ^ 2) ∧
      (∀ (i j : Fin n) (δ d : ℝ), 0 ≤ δ → 0 ≤ d → ∀ u w : Fin q → H^{s}(E, ℂ),
        (∀ a, ‖u a‖ ≤ δ) → (∀ a, ‖w a‖ ≤ δ) → (∀ a, ‖u a - w a‖ ≤ d) →
          ‖guntherR b hs i j u - guntherR b hs i j w‖ ≤ K * δ * d) := by
  obtain ⟨Cm, hCm, hmul⟩ := exists_norm_mulH_le (E := E)
    (by linarith : Module.finrank ℝ E < 2 * (s - 2))
  have hpi : 0 < 2 * π := by positivity
  have hcoeff2 : ‖(((2 * ((2 * π) ^ 2)⁻¹ : ℝ) : ℂ))‖ = 2 * ((2 * π) ^ 2)⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hd1 : ∀ (p : Fin n) (z : H^{s}(E, ℂ)),
      ‖BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1) (lineDerivH s (b p) z)‖ ≤
        2 * π * ‖z‖ := fun p z ↦
    (BesselPotentialSpace.norm_inclusion_apply_le _ _).trans (norm_lineDerivH_basis_le b s p z)
  have hd2 : ∀ (p r : Fin n) (z : H^{s}(E, ℂ)),
      ‖(lineDerivH (s - 1) (b p) (lineDerivH s (b r) z)).copy (s - 2) (by ring)‖ ≤
        (2 * π) ^ 2 * ‖z‖ := fun p r z ↦ by
    rw [norm_copy']
    calc ‖lineDerivH (s - 1) (b p) (lineDerivH s (b r) z)‖
        ≤ 2 * π * ‖lineDerivH s (b r) z‖ := norm_lineDerivH_basis_le b (s - 1) p _
      _ ≤ 2 * π * (2 * π * ‖z‖) :=
          mul_le_mul_of_nonneg_left (norm_lineDerivH_basis_le b s r z) hpi.le
      _ = (2 * π) ^ 2 * ‖z‖ := by ring
  have h2pi_ne : (2 * π : ℝ) ^ 2 ≠ 0 := by positivity
  refine ⟨(6 + 4 * (n : ℝ)) * (q : ℝ) * Cm * (2 * π) ^ 2, by positivity, ?_, ?_⟩
  · intro i j δ hδ v hv
    rw [guntherR_def]
    rw [norm_copy', norm_besselNegTwoH]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ a : Fin q,
        ‖mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2))
            (BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1)
              (lineDerivH s (b i) (v a)))
            (BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1)
              (lineDerivH s (b j) (v a)))
          + (((2 * ((2 * π) ^ 2)⁻¹ : ℝ) : ℂ)) •
            mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2))
              (laplacianH s (v a))
              ((lineDerivH (s - 1) (b i) (lineDerivH s (b j) (v a))).copy (s - 2) (by ring))
          - (((2 * ((2 * π) ^ 2)⁻¹ : ℝ) : ℂ)) •
            ∑ k : Fin n,
              mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2))
                ((lineDerivH (s - 1) (b k) (lineDerivH s (b i) (v a))).copy (s - 2) (by ring))
                ((lineDerivH (s - 1) (b k) (lineDerivH s (b j) (v a))).copy (s - 2) (by ring))‖ ≤
          (3 + 2 * (n : ℝ)) * Cm * (2 * π) ^ 2 * δ ^ 2 := fun a ↦ by
      have hT1 : ‖mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2))
          (BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1) (lineDerivH s (b i) (v a)))
          (BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1) (lineDerivH s (b j) (v a)))‖
          ≤ Cm * (2 * π) ^ 2 * δ ^ 2 := by
        refine (hmul _ _).trans ?_
        have h1 := (hd1 i (v a)).trans (mul_le_mul_of_nonneg_left (hv a) hpi.le)
        have h2 := (hd1 j (v a)).trans (mul_le_mul_of_nonneg_left (hv a) hpi.le)
        calc Cm * ‖_‖ * ‖_‖ ≤ Cm * (2 * π * δ) * (2 * π * δ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 hCm) h2 (norm_nonneg _) (by positivity)
          _ = Cm * (2 * π) ^ 2 * δ ^ 2 := by ring
      have hT2 : ‖(((2 * ((2 * π) ^ 2)⁻¹ : ℝ) : ℂ)) •
          mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2)) (laplacianH s (v a))
            ((lineDerivH (s - 1) (b i) (lineDerivH s (b j) (v a))).copy (s - 2) (by ring))‖ ≤
          2 * Cm * (2 * π) ^ 2 * δ ^ 2 := by
        rw [norm_smul, hcoeff2]
        have h1 := (norm_laplacianH_le s (v a)).trans
          (mul_le_mul_of_nonneg_left (hv a) (by positivity))
        have h2 := (hd2 i j (v a)).trans (mul_le_mul_of_nonneg_left (hv a) (by positivity))
        have hm : ‖mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2)) (laplacianH s (v a))
            ((lineDerivH (s - 1) (b i) (lineDerivH s (b j) (v a))).copy (s - 2) (by ring))‖ ≤
            Cm * ((2 * π) ^ 2 * δ) * ((2 * π) ^ 2 * δ) :=
          (hmul _ _).trans
            (mul_le_mul (mul_le_mul_of_nonneg_left h1 hCm) h2 (norm_nonneg _) (by positivity))
        refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans (le_of_eq ?_)
        field_simp [h2pi_ne]
      have hT3 : ‖(((2 * ((2 * π) ^ 2)⁻¹ : ℝ) : ℂ)) •
          ∑ k : Fin n, mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2))
            ((lineDerivH (s - 1) (b k) (lineDerivH s (b i) (v a))).copy (s - 2) (by ring))
            ((lineDerivH (s - 1) (b k) (lineDerivH s (b j) (v a))).copy (s - 2) (by ring))‖ ≤
          2 * (n : ℝ) * Cm * (2 * π) ^ 2 * δ ^ 2 := by
        rw [norm_smul, hcoeff2]
        have hs' : ‖∑ k : Fin n, mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2))
            ((lineDerivH (s - 1) (b k) (lineDerivH s (b i) (v a))).copy (s - 2) (by ring))
            ((lineDerivH (s - 1) (b k) (lineDerivH s (b j) (v a))).copy (s - 2) (by ring))‖ ≤
            (n : ℝ) * (Cm * ((2 * π) ^ 2 * δ) * ((2 * π) ^ 2 * δ)) := by
          refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
            (g := fun _ ↦ Cm * ((2 * π) ^ 2 * δ) * ((2 * π) ^ 2 * δ)) fun k _ ↦ ?_).trans ?_)
          · have h1 := (hd2 k i (v a)).trans (mul_le_mul_of_nonneg_left (hv a) (by positivity))
            have h2 := (hd2 k j (v a)).trans (mul_le_mul_of_nonneg_left (hv a) (by positivity))
            exact (hmul _ _).trans
              (mul_le_mul (mul_le_mul_of_nonneg_left h1 hCm) h2 (norm_nonneg _) (by positivity))
          · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            exact le_rfl
        refine (mul_le_mul_of_nonneg_left hs' (by positivity)).trans (le_of_eq ?_)
        field_simp [h2pi_ne]
      exact (norm_sub_le _ _).trans
        ((add_le_add ((norm_add_le _ _).trans (add_le_add hT1 hT2)) hT3).trans
          (le_of_eq (by ring)))
    refine (Finset.sum_le_sum fun a _ ↦ hterm a).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hnn : 0 ≤ (q : ℝ) * Cm * (2 * π) ^ 2 * δ ^ 2 := by positivity
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  · intro i j δ d hδ hd u w hu hw huw
    rw [guntherR_def, guntherR_def]
    rw [← copy_sub', norm_copy', ← map_sub, norm_besselNegTwoH, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ a : Fin q,
        ‖(mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2))
            (BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1)
              (lineDerivH s (b i) (u a)))
            (BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1)
              (lineDerivH s (b j) (u a)))
          + (((2 * ((2 * π) ^ 2)⁻¹ : ℝ) : ℂ)) •
            mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2)) (laplacianH s (u a))
              ((lineDerivH (s - 1) (b i) (lineDerivH s (b j) (u a))).copy (s - 2) (by ring))
          - (((2 * ((2 * π) ^ 2)⁻¹ : ℝ) : ℂ)) •
            ∑ k : Fin n, mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2))
              ((lineDerivH (s - 1) (b k) (lineDerivH s (b i) (u a))).copy (s - 2) (by ring))
              ((lineDerivH (s - 1) (b k) (lineDerivH s (b j) (u a))).copy (s - 2) (by ring))) -
         (mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2))
            (BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1)
              (lineDerivH s (b i) (w a)))
            (BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1)
              (lineDerivH s (b j) (w a)))
          + (((2 * ((2 * π) ^ 2)⁻¹ : ℝ) : ℂ)) •
            mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2)) (laplacianH s (w a))
              ((lineDerivH (s - 1) (b i) (lineDerivH s (b j) (w a))).copy (s - 2) (by ring))
          - (((2 * ((2 * π) ^ 2)⁻¹ : ℝ) : ℂ)) •
            ∑ k : Fin n, mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2))
              ((lineDerivH (s - 1) (b k) (lineDerivH s (b i) (w a))).copy (s - 2) (by ring))
              ((lineDerivH (s - 1) (b k) (lineDerivH s (b j) (w a))).copy (s - 2) (by ring)))‖ ≤
          (6 + 4 * (n : ℝ)) * Cm * (2 * π) ^ 2 * δ * d := fun a ↦ by
      have hrearr : ∀ x1 x2 x3 y1 y2 y3 : H^{s - 2}(E, ℂ),
          (x1 + x2 - x3) - (y1 + y2 - y3) = (x1 - y1) + (x2 - y2) - (x3 - y3) := by
        intro _ _ _ _ _ _; abel
      rw [hrearr]
      have hT1 : ‖mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2))
            (BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1)
              (lineDerivH s (b i) (u a)))
            (BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1)
              (lineDerivH s (b j) (u a))) -
          mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2))
            (BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1)
              (lineDerivH s (b i) (w a)))
            (BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1)
              (lineDerivH s (b j) (w a)))‖
          ≤ 2 * Cm * (2 * π) ^ 2 * δ * d := by
        refine (norm_mulH_sub_le _ hmul _ _ _ _).trans ?_
        have h1 : ‖BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1)
            (lineDerivH s (b i) (u a)) -
            BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1)
              (lineDerivH s (b i) (w a))‖ ≤ 2 * π * d := by
          rw [← map_sub, ← map_sub]
          exact (hd1 i _).trans (mul_le_mul_of_nonneg_left (huw a) hpi.le)
        have h2 := (hd1 j (u a)).trans (mul_le_mul_of_nonneg_left (hu a) hpi.le)
        have h3 := (hd1 i (w a)).trans (mul_le_mul_of_nonneg_left (hw a) hpi.le)
        have h4 : ‖BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1)
            (lineDerivH s (b j) (u a)) -
            BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1)
              (lineDerivH s (b j) (w a))‖ ≤ 2 * π * d := by
          rw [← map_sub, ← map_sub]
          exact (hd1 j _).trans (mul_le_mul_of_nonneg_left (huw a) hpi.le)
        have hA := mul_le_mul (mul_le_mul_of_nonneg_left h1 hCm) h2 (norm_nonneg _) (by positivity)
        have hB := mul_le_mul (mul_le_mul_of_nonneg_left h3 hCm) h4 (norm_nonneg _) (by positivity)
        linarith
      have hT2 : ‖(((2 * ((2 * π) ^ 2)⁻¹ : ℝ) : ℂ)) •
            mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2)) (laplacianH s (u a))
              ((lineDerivH (s - 1) (b i) (lineDerivH s (b j) (u a))).copy (s - 2) (by ring)) -
          (((2 * ((2 * π) ^ 2)⁻¹ : ℝ) : ℂ)) •
            mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2)) (laplacianH s (w a))
              ((lineDerivH (s - 1) (b i) (lineDerivH s (b j) (w a))).copy (s - 2) (by ring))‖ ≤
          4 * Cm * (2 * π) ^ 2 * δ * d := by
        rw [← smul_sub, norm_smul, hcoeff2]
        have hm : ‖mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2)) (laplacianH s (u a))
              ((lineDerivH (s - 1) (b i) (lineDerivH s (b j) (u a))).copy (s - 2) (by ring)) -
            mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2)) (laplacianH s (w a))
              ((lineDerivH (s - 1) (b i) (lineDerivH s (b j) (w a))).copy (s - 2) (by ring))‖ ≤
            2 * Cm * ((2 * π) ^ 2 * d) * ((2 * π) ^ 2 * δ) := by
          refine (norm_mulH_sub_le _ hmul _ _ _ _).trans ?_
          have h1 : ‖laplacianH s (u a) - laplacianH s (w a)‖ ≤ (2 * π) ^ 2 * d := by
            rw [← map_sub]
            exact (norm_laplacianH_le s _).trans (mul_le_mul_of_nonneg_left (huw a) (by positivity))
          have h2 := (hd2 i j (u a)).trans (mul_le_mul_of_nonneg_left (hu a) (by positivity))
          have h3 := (norm_laplacianH_le s (w a)).trans
            (mul_le_mul_of_nonneg_left (hw a) (by positivity))
          have h4 : ‖(lineDerivH (s - 1) (b i) (lineDerivH s (b j) (u a))).copy (s - 2) (by ring) -
              (lineDerivH (s - 1) (b i) (lineDerivH s (b j) (w a))).copy (s - 2) (by ring)‖ ≤
              (2 * π) ^ 2 * d := by
            rw [← copy_sub', ← map_sub, ← map_sub]
            exact (hd2 i j _).trans (mul_le_mul_of_nonneg_left (huw a) (by positivity))
          have hA := mul_le_mul (mul_le_mul_of_nonneg_left h1 hCm) h2
            (norm_nonneg _) (by positivity)
          have hB := mul_le_mul (mul_le_mul_of_nonneg_left h3 hCm) h4
            (norm_nonneg _) (by positivity)
          linarith
        refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans (le_of_eq ?_)
        field_simp [h2pi_ne]; ring
      have hT3 : ‖(((2 * ((2 * π) ^ 2)⁻¹ : ℝ) : ℂ)) •
            ∑ k : Fin n, mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2))
              ((lineDerivH (s - 1) (b k) (lineDerivH s (b i) (u a))).copy (s - 2) (by ring))
              ((lineDerivH (s - 1) (b k) (lineDerivH s (b j) (u a))).copy (s - 2) (by ring)) -
          (((2 * ((2 * π) ^ 2)⁻¹ : ℝ) : ℂ)) •
            ∑ k : Fin n, mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2))
              ((lineDerivH (s - 1) (b k) (lineDerivH s (b i) (w a))).copy (s - 2) (by ring))
              ((lineDerivH (s - 1) (b k) (lineDerivH s (b j) (w a))).copy (s - 2) (by ring))‖ ≤
          4 * (n : ℝ) * Cm * (2 * π) ^ 2 * δ * d := by
        rw [← smul_sub, norm_smul, hcoeff2, ← Finset.sum_sub_distrib]
        have hs' : ‖∑ k : Fin n,
            (mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2))
              ((lineDerivH (s - 1) (b k) (lineDerivH s (b i) (u a))).copy (s - 2) (by ring))
              ((lineDerivH (s - 1) (b k) (lineDerivH s (b j) (u a))).copy (s - 2) (by ring)) -
             mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2))
              ((lineDerivH (s - 1) (b k) (lineDerivH s (b i) (w a))).copy (s - 2) (by ring))
              ((lineDerivH (s - 1) (b k) (lineDerivH s (b j) (w a))).copy (s - 2) (by ring)))‖ ≤
            (n : ℝ) * (2 * Cm * ((2 * π) ^ 2 * d) * ((2 * π) ^ 2 * δ)) := by
          refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
            (g := fun _ ↦ 2 * Cm * ((2 * π) ^ 2 * d) * ((2 * π) ^ 2 * δ)) fun k _ ↦ ?_).trans ?_)
          · refine (norm_mulH_sub_le _ hmul _ _ _ _).trans ?_
            have h1 : ‖(lineDerivH (s - 1) (b k)
                  (lineDerivH s (b i) (u a))).copy (s - 2) (by ring) -
                (lineDerivH (s - 1) (b k)
                  (lineDerivH s (b i) (w a))).copy (s - 2) (by ring)‖ ≤
                (2 * π) ^ 2 * d := by
              rw [← copy_sub', ← map_sub, ← map_sub]
              exact (hd2 k i _).trans (mul_le_mul_of_nonneg_left (huw a) (by positivity))
            have h2 := (hd2 k j (u a)).trans (mul_le_mul_of_nonneg_left (hu a) (by positivity))
            have h3 := (hd2 k i (w a)).trans (mul_le_mul_of_nonneg_left (hw a) (by positivity))
            have h4 : ‖(lineDerivH (s - 1) (b k)
                  (lineDerivH s (b j) (u a))).copy (s - 2) (by ring) -
                (lineDerivH (s - 1) (b k)
                  (lineDerivH s (b j) (w a))).copy (s - 2) (by ring)‖ ≤
                (2 * π) ^ 2 * d := by
              rw [← copy_sub', ← map_sub, ← map_sub]
              exact (hd2 k j _).trans (mul_le_mul_of_nonneg_left (huw a) (by positivity))
            have hA := mul_le_mul (mul_le_mul_of_nonneg_left h1 hCm) h2
              (norm_nonneg _) (by positivity)
            have hB := mul_le_mul (mul_le_mul_of_nonneg_left h3 hCm) h4
              (norm_nonneg _) (by positivity)
            linarith
          · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            exact le_rfl
        refine (mul_le_mul_of_nonneg_left hs' (by positivity)).trans (le_of_eq ?_)
        field_simp [h2pi_ne]; ring
      exact (norm_sub_le _ _).trans
        ((add_le_add ((norm_add_le _ _).trans (add_le_add hT1 hT2)) hT3).trans
          (le_of_eq (by ring)))
    refine (Finset.sum_le_sum fun a _ ↦ hterm a).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by ring)

end GuntherLipschitz

/-! ### Section 2: `s`-Independent Top-Order Estimates and Uniform `L^∞` Inheritance -/

section GuntherTopNorm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `s`-independent top-order `L²` bound on `diffQuotH s τ e (guntherPhi b hs j v)`. -/
theorem exists_topNorm_diffQuotH_guntherPhi_le {n q : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    {s : ℕ} (hs5 : Module.finrank ℝ E + 5 ≤ s)
    {D : ℝ} (hD : 0 ≤ D) (j : Fin n) (e : E) (v : Fin q → H^{(s : ℝ)}(E, ℂ))
    (hlap_ae : ∀ a, ∀ᵐ x ∂(volume : Measure E),
      ‖toLpZeroH (sub_nonneg.mpr (by exact_mod_cast (by omega : 2 ≤ s)))
        (laplacianH (s : ℝ) (v a)) x‖ ≤ D)
    (hd1_ae : ∀ a, ∀ᵐ x ∂(volume : Measure E),
      ‖toLpZeroH (sub_nonneg.mpr (by exact_mod_cast (by omega : 2 ≤ s)))
        (BesselPotentialSpace.inclusion (by linarith : (s : ℝ) - 2 ≤ (s : ℝ) - 1)
          (lineDerivH (s : ℝ) (b j) (v a))) x‖ ≤ D) :
    let hs : Module.finrank ℝ E + 4 < 2 * (s : ℝ) := by
      exact_mod_cast (by omega : Module.finrank ℝ E + 4 < 2 * s)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ,
      topNorm b s (diffQuotH (s : ℝ) τ e (guntherPhi b hs j v)) ≤
        Real.sqrt n * D * (∑ a : Fin q, topNorm b s (diffQuotH (s : ℝ) τ e (v a))) + C := by
  intro hs
  let k : ℕ := s - 2
  have hk : Module.finrank ℝ E + 3 ≤ k := by omega
  have hks : k + 2 = s := by omega
  have hkr : (k : ℝ) = (s : ℝ) - 2 := by
    have h2 : ((k + 2 : ℕ) : ℝ) = (s : ℝ) := by exact_mod_cast hks
    push_cast at h2; linarith
  have hk1 : ((k + 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
    have h2 : ((k + 2 : ℕ) : ℝ) = (s : ℝ) := by exact_mod_cast hks
    push_cast at h2 ⊢; linarith
  have hk_alg : Module.finrank ℝ E < 2 * (k : ℝ) := by
    exact_mod_cast (by omega : Module.finrank ℝ E < 2 * k)
  let lapK : Fin q → H^{(k : ℝ)}(E, ℂ) := fun a ↦ (laplacianH (s : ℝ) (v a)).copy (k : ℝ) hkr.symm
  let d1K1 : Fin q → H^{((k + 1 : ℕ) : ℝ)}(E, ℂ) := fun a ↦
    (lineDerivH (s : ℝ) (b j) (v a)).copy ((k + 1 : ℕ) : ℝ) hk1.symm
  let d1K : Fin q → H^{(k : ℝ)}(E, ℂ) := fun a ↦
    BesselPotentialSpace.inclusion (by push_cast; linarith) (d1K1 a)
  have hterm : ∀ a : Fin q, ∃ Ca : ℝ, 0 ≤ Ca ∧ ∀ τ : ℝ,
      topNorm b k (diffQuotH (k : ℝ) τ e (mulH hk_alg (lapK a) (d1K a))) ≤
        Real.sqrt n * D * topNorm b s (diffQuotH (s : ℝ) τ e (v a)) + Ca := by
    intro a
    have hlap' : ∀ᵐ x ∂(volume : Measure E), ‖toLpZeroH (Nat.cast_nonneg k) (lapK a) x‖ ≤ D := by
      have hEq : toLpZeroH (Nat.cast_nonneg k) (lapK a) =
          toLpZeroH (sub_nonneg.mpr (by exact_mod_cast (by omega : 2 ≤ s)))
            (laplacianH (s : ℝ) (v a)) :=
        toLpZeroH_eq_of_toDistr_eq _ _ (by simp [lapK, toDistr_copy'])
      rw [hEq]; exact hlap_ae a
    have hd1' : ∀ᵐ x ∂(volume : Measure E), ‖toLpZeroH (Nat.cast_nonneg k) (d1K a) x‖ ≤ D := by
      have hEq : toLpZeroH (Nat.cast_nonneg k) (d1K a) =
          toLpZeroH (sub_nonneg.mpr (by exact_mod_cast (by omega : 2 ≤ s)))
            (BesselPotentialSpace.inclusion (by linarith : (s : ℝ) - 2 ≤ (s : ℝ) - 1)
              (lineDerivH (s : ℝ) (b j) (v a))) :=
        toLpZeroH_eq_of_toDistr_eq _ _ (by simp [d1K, d1K1, toDistr_copy'])
      rw [hEq]; exact hd1_ae a
    obtain ⟨C1, hC1, hmul_le⟩ :=
      exists_topNorm_diffQuotH_mulH_le b hk hD hD (lapK a) (d1K a) hlap' hd1' e
    obtain ⟨C2, hC2, hsucc_le⟩ := exists_topNorm_diffQuotH_le_of_succ b k e (d1K1 a)
    refine ⟨D * C2 + C1, add_nonneg (mul_nonneg hD hC2) hC1, fun τ ↦ ?_⟩
    have hlap_top : topNorm b k (diffQuotH (k : ℝ) τ e (lapK a)) ≤
        Real.sqrt n * topNorm b s (diffQuotH (s : ℝ) τ e (v a)) := by
      have hEq : diffQuotH (k : ℝ) τ e (lapK a) =
          (laplacianH ((k + 2 : ℕ) : ℝ) ((diffQuotH (s : ℝ) τ e (v a)).copy ((k + 2 : ℕ) : ℝ)
            (by rw [hks]))).copy (k : ℝ) (by push_cast; ring) := by
        refine BesselPotentialSpace.ext ?_
        have hcomm := congrArg BesselPotentialSpace.toDistr
          (diffQuotH_laplacianH b (s : ℝ) τ e (v a))
        simpa [lapK, toDistr_copy', toDistr_diffQuotH, toDistr_laplacianH] using hcomm
      rw [hEq]
      refine (topNorm_laplacianH_le b k _).trans (le_of_eq ?_)
      rw [topNorm_copy_nat b hks.symm]
    have h1 := hmul_le τ
    have h2 := mul_le_mul_of_nonneg_left (hsucc_le τ) hD
    have h3 := mul_le_mul_of_nonneg_left hlap_top hD
    linarith
  choose Ca hCa_nn hCa_le using hterm
  refine ⟨∑ a : Fin q, Ca a, Finset.sum_nonneg fun a _ ↦ hCa_nn a, fun τ ↦ ?_⟩
  have hphi_eq : (diffQuotH (s : ℝ) τ e (guntherPhi b hs j v)).copy ((k + 2 : ℕ) : ℝ)
        (by rw [hks]) =
      (besselNegTwoH (k : ℝ)
        ((-((((2 * π) ^ 2)⁻¹ : ℝ) : ℂ)) •
          ∑ a : Fin q, diffQuotH (k : ℝ) τ e (mulH hk_alg (lapK a) (d1K a)))).copy
        ((k + 2 : ℕ) : ℝ) (by push_cast; ring) := by
    refine BesselPotentialSpace.ext ?_
    rw [guntherPhi_def]
    have h1 := congrArg BesselPotentialSpace.toDistr (diffQuotH_besselNegTwoH ((s : ℝ) - 2) τ e
      ((-((((2 * π) ^ 2)⁻¹ : ℝ) : ℂ)) •
        ∑ a : Fin q, mulH (by linarith : Module.finrank ℝ E < 2 * ((s : ℝ) - 2))
          (laplacianH (s : ℝ) (v a))
          (BesselPotentialSpace.inclusion (by linarith : (s : ℝ) - 2 ≤ (s : ℝ) - 1)
            (lineDerivH (s : ℝ) (b j) (v a)))))
    simp only [toDistr_diffQuotH, toDistr_besselNegTwoH] at h1
    rw [toDistr_copy', toDistr_copy', toDistr_diffQuotH, toDistr_copy', toDistr_besselNegTwoH,
      toDistr_besselNegTwoH, ← h1]
    congr 1
    simp only [BesselPotentialSpace.toDistr_smul, toDistr_sum_H, map_smul, map_sum,
      toDistr_diffQuotH]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    exact toDistr_mulH_congr _ hk_alg (by simp [lapK, toDistr_copy'])
      (by simp [d1K, d1K1, toDistr_copy'])
  rw [← topNorm_copy_nat b hks.symm, hphi_eq]
  refine (topNorm_besselNegTwoH_le b k _).trans ?_
  rw [topNorm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← mul_assoc,
    mul_inv_cancel₀ (by positivity : (2 * π : ℝ) ^ 2 ≠ 0), one_mul]
  refine (topNorm_sum_le b k Finset.univ _).trans ?_
  refine (Finset.sum_le_sum fun a _ ↦ hCa_le a τ).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.mul_sum]

/-- `s`-independent top-order `L²` bound on `diffQuotH s τ e (guntherR b hs i j v)`. -/
theorem exists_topNorm_diffQuotH_guntherR_le {n q : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    {s : ℕ} (hs5 : Module.finrank ℝ E + 5 ≤ s)
    {D : ℝ} (hD : 0 ≤ D) (i j : Fin n) (e : E) (v : Fin q → H^{(s : ℝ)}(E, ℂ))
    (hlap_ae : ∀ a, ∀ᵐ x ∂(volume : Measure E),
      ‖toLpZeroH (sub_nonneg.mpr (by exact_mod_cast (by omega : 2 ≤ s)))
        (laplacianH (s : ℝ) (v a)) x‖ ≤ D)
    (hd1_ae : ∀ a p, ∀ᵐ x ∂(volume : Measure E),
      ‖toLpZeroH (sub_nonneg.mpr (by exact_mod_cast (by omega : 2 ≤ s)))
        (BesselPotentialSpace.inclusion (by linarith : (s : ℝ) - 2 ≤ (s : ℝ) - 1)
          (lineDerivH (s : ℝ) (b p) (v a))) x‖ ≤ D)
    (hd2_ae : ∀ a p r, ∀ᵐ x ∂(volume : Measure E),
      ‖toLpZeroH (sub_nonneg.mpr (by exact_mod_cast (by omega : 2 ≤ s)))
        ((lineDerivH ((s : ℝ) - 1) (b p) (lineDerivH (s : ℝ) (b r) (v a))).copy ((s : ℝ) - 2)
          (by ring)) x‖ ≤ D) :
    let hs : Module.finrank ℝ E + 4 < 2 * (s : ℝ) := by
      exact_mod_cast (by omega : Module.finrank ℝ E + 4 < 2 * s)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ,
      topNorm b s (diffQuotH (s : ℝ) τ e (guntherR b hs i j v)) ≤
        (2 * (1 + Real.sqrt n) + 4 * (n : ℝ)) * D *
          (∑ a : Fin q, topNorm b s (diffQuotH (s : ℝ) τ e (v a))) + C := by
  intro hs
  let k : ℕ := s - 2
  have hk : Module.finrank ℝ E + 3 ≤ k := by omega
  have hks : k + 2 = s := by omega
  have hkr : (k : ℝ) = (s : ℝ) - 2 := by
    have h2 : ((k + 2 : ℕ) : ℝ) = (s : ℝ) := by exact_mod_cast hks
    push_cast at h2; linarith
  have hk1 : ((k + 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
    have h2 : ((k + 2 : ℕ) : ℝ) = (s : ℝ) := by exact_mod_cast hks
    push_cast at h2 ⊢; linarith
  have hk_alg : Module.finrank ℝ E < 2 * (k : ℝ) := by
    exact_mod_cast (by omega : Module.finrank ℝ E < 2 * k)
  let lapK : Fin q → H^{(k : ℝ)}(E, ℂ) := fun a ↦ (laplacianH (s : ℝ) (v a)).copy (k : ℝ) hkr.symm
  let d1K1 : Fin q → Fin n → H^{((k + 1 : ℕ) : ℝ)}(E, ℂ) := fun a p ↦
    (lineDerivH (s : ℝ) (b p) (v a)).copy ((k + 1 : ℕ) : ℝ) hk1.symm
  let d1K : Fin q → Fin n → H^{(k : ℝ)}(E, ℂ) := fun a p ↦
    BesselPotentialSpace.inclusion (by push_cast; linarith) (d1K1 a p)
  let d2K : Fin q → Fin n → Fin n → H^{(k : ℝ)}(E, ℂ) := fun a p r ↦
    (lineDerivH ((s : ℝ) - 1) (b p) (lineDerivH (s : ℝ) (b r) (v a))).copy (k : ℝ)
      (by linarith [hkr])
  have hlap_top : ∀ a τ, topNorm b k (diffQuotH (k : ℝ) τ e (lapK a)) ≤
      Real.sqrt n * topNorm b s (diffQuotH (s : ℝ) τ e (v a)) := fun a τ ↦ by
    have hEq : diffQuotH (k : ℝ) τ e (lapK a) =
        (laplacianH ((k + 2 : ℕ) : ℝ) ((diffQuotH (s : ℝ) τ e (v a)).copy ((k + 2 : ℕ) : ℝ)
          (by rw [hks]))).copy (k : ℝ) (by push_cast; ring) := by
      refine BesselPotentialSpace.ext ?_
      have hcomm := congrArg BesselPotentialSpace.toDistr
        (diffQuotH_laplacianH b (s : ℝ) τ e (v a))
      simpa [lapK, toDistr_copy', toDistr_diffQuotH, toDistr_laplacianH] using hcomm
    rw [hEq]
    refine (topNorm_laplacianH_le b k _).trans (le_of_eq ?_)
    rw [topNorm_copy_nat b hks.symm]
  have hd2_top : ∀ a p r τ, topNorm b k (diffQuotH (k : ℝ) τ e (d2K a p r)) ≤
      topNorm b s (diffQuotH (s : ℝ) τ e (v a)) := fun a p r τ ↦ by
    have hEq : diffQuotH (k : ℝ) τ e (d2K a p r) =
        (lineDerivH (((k + 2 : ℕ) : ℝ) - 1) (b p) (lineDerivH ((k + 2 : ℕ) : ℝ) (b r)
          ((diffQuotH (s : ℝ) τ e (v a)).copy ((k + 2 : ℕ) : ℝ)
            (by rw [hks])))).copy (k : ℝ) (by push_cast; ring) := by
      refine BesselPotentialSpace.ext ?_
      have h1 := congrArg BesselPotentialSpace.toDistr
        (diffQuotH_lineDerivH (s : ℝ) τ e (b r) (v a))
      have h2 := congrArg BesselPotentialSpace.toDistr
        (diffQuotH_lineDerivH ((s : ℝ) - 1) τ e (b p) (lineDerivH (s : ℝ) (b r) (v a)))
      simp only [d2K, toDistr_copy', toDistr_diffQuotH, toDistr_lineDerivH] at h1 h2 ⊢
      rw [← h2, ← h1]
    rw [hEq]
    refine (topNorm_lineDerivH_two_le b k p r _).trans (le_of_eq ?_)
    exact topNorm_copy_nat b hks.symm _
  have hterm : ∀ a : Fin q, ∃ Ca : ℝ, 0 ≤ Ca ∧ ∀ τ : ℝ,
      (2 * π) ^ 2 * topNorm b k (diffQuotH (k : ℝ) τ e
        (mulH hk_alg (d1K a i) (d1K a j)
          + (((2 * ((2 * π) ^ 2)⁻¹ : ℝ) : ℂ)) • mulH hk_alg (lapK a) (d2K a i j)
          - (((2 * ((2 * π) ^ 2)⁻¹ : ℝ) : ℂ)) •
            ∑ p : Fin n, mulH hk_alg (d2K a p i) (d2K a p j))) ≤
        (2 * (1 + Real.sqrt n) + 4 * (n : ℝ)) * D *
          topNorm b s (diffQuotH (s : ℝ) τ e (v a)) + Ca := by
    intro a
    have hlap' : ∀ᵐ x ∂(volume : Measure E), ‖toLpZeroH (Nat.cast_nonneg k) (lapK a) x‖ ≤ D := by
      have hEq : toLpZeroH (Nat.cast_nonneg k) (lapK a) =
          toLpZeroH (sub_nonneg.mpr (by exact_mod_cast (by omega : 2 ≤ s)))
            (laplacianH (s : ℝ) (v a)) :=
        toLpZeroH_eq_of_toDistr_eq _ _ (by simp [lapK, toDistr_copy'])
      rw [hEq]; exact hlap_ae a
    have hd1' : ∀ p, ∀ᵐ x ∂(volume : Measure E),
        ‖toLpZeroH (Nat.cast_nonneg k) (d1K a p) x‖ ≤ D := fun p ↦ by
      have hEq : toLpZeroH (Nat.cast_nonneg k) (d1K a p) =
          toLpZeroH (sub_nonneg.mpr (by exact_mod_cast (by omega : 2 ≤ s)))
            (BesselPotentialSpace.inclusion (by linarith : (s : ℝ) - 2 ≤ (s : ℝ) - 1)
              (lineDerivH (s : ℝ) (b p) (v a))) :=
        toLpZeroH_eq_of_toDistr_eq _ _ (by simp [d1K, d1K1, toDistr_copy'])
      rw [hEq]; exact hd1_ae a p
    have hd2' : ∀ p r, ∀ᵐ x ∂(volume : Measure E),
        ‖toLpZeroH (Nat.cast_nonneg k) (d2K a p r) x‖ ≤ D := fun p r ↦ by
      have hEq : toLpZeroH (Nat.cast_nonneg k) (d2K a p r) =
          toLpZeroH (sub_nonneg.mpr (by exact_mod_cast (by omega : 2 ≤ s)))
            ((lineDerivH ((s : ℝ) - 1) (b p) (lineDerivH (s : ℝ) (b r) (v a))).copy ((s : ℝ) - 2)
              (by ring)) :=
        toLpZeroH_eq_of_toDistr_eq _ _ (by simp [d2K, toDistr_copy'])
      rw [hEq]; exact hd2_ae a p r
    obtain ⟨C1, hC1, hm1⟩ :=
      exists_topNorm_diffQuotH_mulH_le b hk hD hD (d1K a i) (d1K a j) (hd1' i) (hd1' j) e
    obtain ⟨Ci1, hCi1, hsi⟩ := exists_topNorm_diffQuotH_le_of_succ b k e (d1K1 a i)
    obtain ⟨Cj1, hCj1, hsj⟩ := exists_topNorm_diffQuotH_le_of_succ b k e (d1K1 a j)
    obtain ⟨C2, hC2, hm2⟩ :=
      exists_topNorm_diffQuotH_mulH_le b hk hD hD (lapK a) (d2K a i j) hlap' (hd2' i j) e
    have hmp : ∀ p : Fin n, ∃ Cp : ℝ, 0 ≤ Cp ∧ ∀ τ : ℝ,
        topNorm b k (diffQuotH (k : ℝ) τ e (mulH hk_alg (d2K a p i) (d2K a p j))) ≤
          2 * D * topNorm b s (diffQuotH (s : ℝ) τ e (v a)) + Cp := fun p ↦ by
      obtain ⟨Cp, hCp, hle⟩ :=
        exists_topNorm_diffQuotH_mulH_le b hk hD hD (d2K a p i) (d2K a p j) (hd2' p i) (hd2' p j) e
      refine ⟨Cp, hCp, fun τ ↦ ?_⟩
      have h1 := hle τ
      have h2 := mul_le_mul_of_nonneg_left (hd2_top a p j τ) hD
      have h3 := mul_le_mul_of_nonneg_left (hd2_top a p i τ) hD
      linarith
    choose Cp hCp_nn hCp_le using hmp
    have hCp_sum_nn : 0 ≤ ∑ p : Fin n, Cp p := Finset.sum_nonneg fun p _ ↦ hCp_nn p
    refine ⟨(2 * π) ^ 2 * (D * Cj1 + D * Ci1 + C1) + 2 * C2 + 2 * ∑ p : Fin n, Cp p,
      by positivity, fun τ ↦ ?_⟩
    rw [map_sub, map_add, map_smul, map_smul, map_sum]
    have htri : topNorm b k
        (diffQuotH (k : ℝ) τ e (mulH hk_alg (d1K a i) (d1K a j)) +
          (((2 * ((2 * π) ^ 2)⁻¹ : ℝ) : ℂ)) •
            diffQuotH (k : ℝ) τ e (mulH hk_alg (lapK a) (d2K a i j)) -
          (((2 * ((2 * π) ^ 2)⁻¹ : ℝ) : ℂ)) •
            ∑ p : Fin n, diffQuotH (k : ℝ) τ e (mulH hk_alg (d2K a p i) (d2K a p j))) ≤
        topNorm b k (diffQuotH (k : ℝ) τ e (mulH hk_alg (d1K a i) (d1K a j))) +
        2 * ((2 * π) ^ 2)⁻¹ *
          topNorm b k (diffQuotH (k : ℝ) τ e (mulH hk_alg (lapK a) (d2K a i j))) +
        2 * ((2 * π) ^ 2)⁻¹ *
          ∑ p : Fin n,
            topNorm b k (diffQuotH (k : ℝ) τ e (mulH hk_alg (d2K a p i) (d2K a p j))) := by
      refine (topNorm_sub_le b k _ _).trans ((add_le_add (topNorm_add_le b k _ _) le_rfl).trans ?_)
      have hsc : ‖(((2 * ((2 * π) ^ 2)⁻¹ : ℝ) : ℂ))‖ = 2 * ((2 * π) ^ 2)⁻¹ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [topNorm_smul, topNorm_smul, hsc]
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (topNorm_sum_le b k Finset.univ _) (by positivity))
    have hmul_tri := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ (2 * π) ^ 2)
    have hb1 : topNorm b k (diffQuotH (k : ℝ) τ e (mulH hk_alg (d1K a i) (d1K a j))) ≤
        D * Cj1 + D * Ci1 + C1 := by
      have h1 := hm1 τ
      have h2 := mul_le_mul_of_nonneg_left (hsj τ) hD
      have h3 := mul_le_mul_of_nonneg_left (hsi τ) hD
      linarith
    have hb2 : topNorm b k (diffQuotH (k : ℝ) τ e (mulH hk_alg (lapK a) (d2K a i j))) ≤
        (1 + Real.sqrt n) * D * topNorm b s (diffQuotH (s : ℝ) τ e (v a)) + C2 := by
      have h1 := hm2 τ
      have h2 := mul_le_mul_of_nonneg_left (hd2_top a i j τ) hD
      have h3 := mul_le_mul_of_nonneg_left (hlap_top a τ) hD
      linarith
    have hb3 : ∑ p : Fin n,
          topNorm b k (diffQuotH (k : ℝ) τ e (mulH hk_alg (d2K a p i) (d2K a p j))) ≤
        2 * (n : ℝ) * D * topNorm b s (diffQuotH (s : ℝ) τ e (v a)) + ∑ p : Fin n, Cp p := by
      refine (Finset.sum_le_sum fun p _ ↦ hCp_le p τ).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    have hb1' := mul_le_mul_of_nonneg_left hb1 (by positivity : (0 : ℝ) ≤ (2 * π) ^ 2)
    have hstep : (2 * π) ^ 2 *
        (topNorm b k (diffQuotH (k : ℝ) τ e (mulH hk_alg (d1K a i) (d1K a j))) +
        2 * ((2 * π) ^ 2)⁻¹ *
          topNorm b k (diffQuotH (k : ℝ) τ e (mulH hk_alg (lapK a) (d2K a i j))) +
        2 * ((2 * π) ^ 2)⁻¹ *
          ∑ p : Fin n,
            topNorm b k (diffQuotH (k : ℝ) τ e (mulH hk_alg (d2K a p i) (d2K a p j)))) =
        (2 * π) ^ 2 * topNorm b k (diffQuotH (k : ℝ) τ e (mulH hk_alg (d1K a i) (d1K a j))) +
        2 * topNorm b k (diffQuotH (k : ℝ) τ e (mulH hk_alg (lapK a) (d2K a i j))) +
        2 * ∑ p : Fin n,
          topNorm b k (diffQuotH (k : ℝ) τ e (mulH hk_alg (d2K a p i) (d2K a p j))) := by
      have hne : (2 * π : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp [hne]
    linarith
  choose Ca hCa_nn hCa_le using hterm
  refine ⟨∑ a : Fin q, Ca a, Finset.sum_nonneg fun a _ ↦ hCa_nn a, fun τ ↦ ?_⟩
  have hR_eq : (diffQuotH (s : ℝ) τ e (guntherR b hs i j v)).copy ((k + 2 : ℕ) : ℝ)
        (by rw [hks]) =
      (besselNegTwoH (k : ℝ)
        (∑ a : Fin q, diffQuotH (k : ℝ) τ e
          (mulH hk_alg (d1K a i) (d1K a j)
            + (((2 * ((2 * π) ^ 2)⁻¹ : ℝ) : ℂ)) • mulH hk_alg (lapK a) (d2K a i j)
            - (((2 * ((2 * π) ^ 2)⁻¹ : ℝ) : ℂ)) •
              ∑ p : Fin n, mulH hk_alg (d2K a p i) (d2K a p j)))).copy
        ((k + 2 : ℕ) : ℝ) (by push_cast; ring) := by
    refine BesselPotentialSpace.ext ?_
    rw [guntherR_def]
    have h1 := congrArg BesselPotentialSpace.toDistr (diffQuotH_besselNegTwoH ((s : ℝ) - 2) τ e
      (∑ a : Fin q,
        (mulH (by linarith : Module.finrank ℝ E < 2 * ((s : ℝ) - 2))
            (BesselPotentialSpace.inclusion (by linarith : (s : ℝ) - 2 ≤ (s : ℝ) - 1)
              (lineDerivH (s : ℝ) (b i) (v a)))
            (BesselPotentialSpace.inclusion (by linarith : (s : ℝ) - 2 ≤ (s : ℝ) - 1)
              (lineDerivH (s : ℝ) (b j) (v a)))
          + (((2 * ((2 * π) ^ 2)⁻¹ : ℝ) : ℂ)) •
            mulH (by linarith : Module.finrank ℝ E < 2 * ((s : ℝ) - 2)) (laplacianH (s : ℝ) (v a))
              ((lineDerivH ((s : ℝ) - 1) (b i) (lineDerivH (s : ℝ) (b j) (v a))).copy ((s : ℝ) - 2)
                (by ring))
          - (((2 * ((2 * π) ^ 2)⁻¹ : ℝ) : ℂ)) •
            ∑ p : Fin n, mulH (by linarith : Module.finrank ℝ E < 2 * ((s : ℝ) - 2))
              ((lineDerivH ((s : ℝ) - 1) (b p) (lineDerivH (s : ℝ) (b i) (v a))).copy ((s : ℝ) - 2)
                (by ring))
              ((lineDerivH ((s : ℝ) - 1) (b p) (lineDerivH (s : ℝ) (b j) (v a))).copy ((s : ℝ) - 2)
                (by ring)))))
    simp only [toDistr_diffQuotH, toDistr_besselNegTwoH] at h1
    rw [toDistr_copy', toDistr_copy', toDistr_diffQuotH, toDistr_copy', toDistr_besselNegTwoH,
      toDistr_besselNegTwoH, ← h1]
    congr 1
    simp only [toDistr_sum_H, map_sum, toDistr_diffQuotH]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    simp only [BesselPotentialSpace.toDistr_sub, BesselPotentialSpace.toDistr_add,
      BesselPotentialSpace.toDistr_smul, toDistr_sum_H]
    congr 1
    · congr 1
      · exact toDistr_mulH_congr _ hk_alg (by simp [d1K, d1K1, toDistr_copy'])
          (by simp [d1K, d1K1, toDistr_copy'])
      · congr 1
        exact toDistr_mulH_congr _ hk_alg (by simp [lapK, toDistr_copy'])
          (by simp [d2K, toDistr_copy'])
    · congr 1
      refine Finset.sum_congr rfl fun p _ ↦
        toDistr_mulH_congr _ hk_alg (by simp [d2K, toDistr_copy']) (by simp [d2K, toDistr_copy'])
  rw [← topNorm_copy_nat b hks.symm, hR_eq]
  refine (topNorm_besselNegTwoH_le b k _).trans ?_
  refine (mul_le_mul_of_nonneg_left (topNorm_sum_le b k Finset.univ _) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun a _ ↦ hCa_le a τ).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.mul_sum]

/-- A.e. `L^∞` bounds on `v_s`, `∂_p v_s`, `Δ v_s`, and `∂_p ∂_r v_s` inherited uniformly from
an `H^{finrank E + 5}` norm bound `‖v0 a‖ ≤ δ`. -/
theorem ae_bounds_of_s0_bound {n q : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    {Cinf : ℝ} (hCinf : 0 ≤ Cinf)
    (hlinf : ∀ u : H^{((Module.finrank ℝ E + 3 : ℕ) : ℝ)}(E, ℂ),
      ∀ᵐ x ∂(volume : Measure E),
        ‖toLpZeroH (Nat.cast_nonneg (Module.finrank ℝ E + 3)) u x‖ ≤ Cinf * ‖u‖)
    {δ : ℝ} (hδ : 0 ≤ δ) (v0 : Fin q → H^{((Module.finrank ℝ E + 5 : ℕ) : ℝ)}(E, ℂ))
    (hv0 : ∀ a, ‖v0 a‖ ≤ δ)
    {s : ℕ} (hs5 : Module.finrank ℝ E + 5 ≤ s) (v : Fin q → H^{(s : ℝ)}(E, ℂ))
    (hvs : ∀ a, (v a).toDistr = (v0 a).toDistr) :
    let D : ℝ := Cinf * ((2 * π) ^ 2 + 2 * π + 1) * δ
    (∀ a, ∀ᵐ x ∂(volume : Measure E), ‖toLpZeroH (Nat.cast_nonneg s) (v a) x‖ ≤ D) ∧
    (∀ a, ∀ᵐ x ∂(volume : Measure E),
      ‖toLpZeroH (sub_nonneg.mpr (by exact_mod_cast (by omega : 2 ≤ s)))
        (laplacianH (s : ℝ) (v a)) x‖ ≤ D) ∧
    (∀ a p, ∀ᵐ x ∂(volume : Measure E),
      ‖toLpZeroH (sub_nonneg.mpr (by exact_mod_cast (by omega : 2 ≤ s)))
        (BesselPotentialSpace.inclusion (by linarith : (s : ℝ) - 2 ≤ (s : ℝ) - 1)
          (lineDerivH (s : ℝ) (b p) (v a))) x‖ ≤ D) ∧
    (∀ a p r, ∀ᵐ x ∂(volume : Measure E),
      ‖toLpZeroH (sub_nonneg.mpr (by exact_mod_cast (by omega : 2 ≤ s)))
        ((lineDerivH ((s : ℝ) - 1) (b p) (lineDerivH (s : ℝ) (b r) (v a))).copy ((s : ℝ) - 2)
          (by ring)) x‖ ≤ D) := by
  intro D
  have hpi : 0 ≤ 2 * π := by positivity
  have hs0_eq : ((Module.finrank ℝ E + 5 : ℕ) : ℝ) - 2 = ((Module.finrank ℝ E + 3 : ℕ) : ℝ) := by
    push_cast; ring
  have hs0_le : ((Module.finrank ℝ E + 3 : ℕ) : ℝ) ≤ ((Module.finrank ℝ E + 5 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : Module.finrank ℝ E + 3 ≤ Module.finrank ℝ E + 5)
  have h1le : (1 : ℝ) ≤ (2 * π) ^ 2 + 2 * π + 1 := by nlinarith
  have h2le : 2 * π ≤ (2 * π) ^ 2 + 2 * π + 1 := by nlinarith
  have h3le : (2 * π) ^ 2 ≤ (2 * π) ^ 2 + 2 * π + 1 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    let u3 : H^{((Module.finrank ℝ E + 3 : ℕ) : ℝ)}(E, ℂ) :=
      BesselPotentialSpace.inclusion hs0_le (v0 a)
    have hEq : toLpZeroH (Nat.cast_nonneg s) (v a) =
        toLpZeroH (Nat.cast_nonneg (Module.finrank ℝ E + 3)) u3 :=
      toLpZeroH_eq_of_toDistr_eq _ _ (by simp [u3, hvs a])
    rw [hEq]
    filter_upwards [hlinf u3] with x hx
    have hnorm : ‖u3‖ ≤ δ :=
      (BesselPotentialSpace.norm_inclusion_apply_le hs0_le (v0 a)).trans (hv0 a)
    calc ‖toLpZeroH (Nat.cast_nonneg (Module.finrank ℝ E + 3)) u3 x‖
        ≤ Cinf * ‖u3‖ := hx
      _ ≤ Cinf * δ := mul_le_mul_of_nonneg_left hnorm hCinf
      _ ≤ D := by dsimp only [D]; nlinarith [mul_nonneg hCinf hδ]
  · intro a
    let u3 : H^{((Module.finrank ℝ E + 3 : ℕ) : ℝ)}(E, ℂ) :=
      (laplacianH ((Module.finrank ℝ E + 5 : ℕ) : ℝ) (v0 a)).copy _ hs0_eq
    have hEq : toLpZeroH (sub_nonneg.mpr (by exact_mod_cast (by omega : 2 ≤ s)))
        (laplacianH (s : ℝ) (v a)) =
        toLpZeroH (Nat.cast_nonneg (Module.finrank ℝ E + 3)) u3 :=
      toLpZeroH_eq_of_toDistr_eq _ _ (by simp [u3, toDistr_copy', hvs a])
    rw [hEq]
    filter_upwards [hlinf u3] with x hx
    have hnorm : ‖u3‖ ≤ (2 * π) ^ 2 * δ := by
      rw [norm_copy']
      exact (norm_laplacianH_le _ _).trans (mul_le_mul_of_nonneg_left (hv0 a) (by positivity))
    calc ‖toLpZeroH (Nat.cast_nonneg (Module.finrank ℝ E + 3)) u3 x‖
        ≤ Cinf * ‖u3‖ := hx
      _ ≤ Cinf * ((2 * π) ^ 2 * δ) := mul_le_mul_of_nonneg_left hnorm hCinf
      _ ≤ D := by dsimp only [D]; nlinarith [mul_nonneg hCinf hδ]
  · intro a p
    let u3 : H^{((Module.finrank ℝ E + 3 : ℕ) : ℝ)}(E, ℂ) :=
      BesselPotentialSpace.inclusion (by push_cast; linarith)
        (lineDerivH ((Module.finrank ℝ E + 5 : ℕ) : ℝ) (b p) (v0 a))
    have hEq : toLpZeroH (sub_nonneg.mpr (by exact_mod_cast (by omega : 2 ≤ s)))
        (BesselPotentialSpace.inclusion (by linarith : (s : ℝ) - 2 ≤ (s : ℝ) - 1)
          (lineDerivH (s : ℝ) (b p) (v a))) =
        toLpZeroH (Nat.cast_nonneg (Module.finrank ℝ E + 3)) u3 :=
      toLpZeroH_eq_of_toDistr_eq _ _ (by simp [u3, hvs a])
    rw [hEq]
    filter_upwards [hlinf u3] with x hx
    have hnorm : ‖u3‖ ≤ 2 * π * δ :=
      (BesselPotentialSpace.norm_inclusion_apply_le _ _).trans
        ((norm_lineDerivH_basis_le b _ p _).trans (mul_le_mul_of_nonneg_left (hv0 a) hpi))
    calc ‖toLpZeroH (Nat.cast_nonneg (Module.finrank ℝ E + 3)) u3 x‖
        ≤ Cinf * ‖u3‖ := hx
      _ ≤ Cinf * (2 * π * δ) := mul_le_mul_of_nonneg_left hnorm hCinf
      _ ≤ D := by dsimp only [D]; nlinarith [mul_nonneg hCinf hδ]
  · intro a p r
    let u3 : H^{((Module.finrank ℝ E + 3 : ℕ) : ℝ)}(E, ℂ) :=
      (lineDerivH (((Module.finrank ℝ E + 5 : ℕ) : ℝ) - 1) (b p)
        (lineDerivH ((Module.finrank ℝ E + 5 : ℕ) : ℝ) (b r) (v0 a))).copy _ (by push_cast; ring)
    have hEq : toLpZeroH (sub_nonneg.mpr (by exact_mod_cast (by omega : 2 ≤ s)))
        ((lineDerivH ((s : ℝ) - 1) (b p) (lineDerivH (s : ℝ) (b r) (v a))).copy ((s : ℝ) - 2)
          (by ring)) =
        toLpZeroH (Nat.cast_nonneg (Module.finrank ℝ E + 3)) u3 :=
      toLpZeroH_eq_of_toDistr_eq _ _ (by simp [u3, toDistr_copy', hvs a])
    rw [hEq]
    filter_upwards [hlinf u3] with x hx
    have hnorm : ‖u3‖ ≤ (2 * π) ^ 2 * δ := by
      rw [norm_copy']
      calc ‖lineDerivH _ (b p) (lineDerivH _ (b r) (v0 a))‖
          ≤ 2 * π * ‖lineDerivH _ (b r) (v0 a)‖ := norm_lineDerivH_basis_le b _ p _
        _ ≤ 2 * π * (2 * π * ‖v0 a‖) :=
            mul_le_mul_of_nonneg_left (norm_lineDerivH_basis_le b _ r _) hpi
        _ ≤ 2 * π * (2 * π * δ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hv0 a) hpi) hpi
        _ = (2 * π) ^ 2 * δ := by ring
    calc ‖toLpZeroH (Nat.cast_nonneg (Module.finrank ℝ E + 3)) u3 x‖
        ≤ Cinf * ‖u3‖ := hx
      _ ≤ Cinf * ((2 * π) ^ 2 * δ) := mul_le_mul_of_nonneg_left hnorm hCinf
      _ ≤ D := by dsimp only [D]; nlinarith [mul_nonneg hCinf hδ]

end GuntherTopNorm

end TauCeti

end
