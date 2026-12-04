module

public import PaperLib.Analysis.NonlinearParabolicRegularity.HodgeSpectrum
public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannGradOp

import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannGradEstimates
import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicBarrier
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Tangential Hodge Vector Heat Kernel, Operators, and Parabolic Bochner Bounds

Constructs the vector heat kernel `hodgeHeatKernel`, harmonic kernel projection
`hodgeHarmonicProjKernel`, and projected Hodge heat kernel `hodgeProjHeatKernel` associated with
a tangential Hodge eigenbasis `H : HodgeEigenbasis hn Ω hΩ ρ`, lifts them to bounded operators
`hodgeHeatOp`, `hodgeHarmonicProjOp`, and `hodgeGradPropOp` on `L^q(Ω; ℝⁿ) → L^p(Ω; ℝⁿ)`, and
proves:

1. Large-time exponential decay `‖hodgeGradPropOp H q p t V‖ ≤ C_L e^{-H.gap * t} ‖V‖` (`t ≥ 1`).
2. Uniform `L^q → L^p` boundedness of `hodgeHarmonicProjOp`.
3. Parabolic Bochner comparison and short-time (`0 < t ≤ 1`) `L^q → L^p` (`2 ≤ q ≤ p < ∞`) and
   `p`-independent `L^p → L^p` bounds for `hodgeHeatOp` on finite Hodge eigenfunction sums.
-/

open MeasureTheory Set Filter TopologicalSpace Topology Real
open PaperLib.Analysis.NonlinearParabolicRegularity
open scoped ENNReal NNReal ContDiff InnerProductSpace BigOperators

namespace TauCeti.PDE

public section

noncomputable section

/-! ### Section 1: Rank-One Outer Product and Hodge Heat Kernels -/

section HodgeKernels

variable {n : ℕ}

/-- Rank-one linear operator `w ↦ ⟪v, w⟫_ℝ • u` on `EuclideanSpace ℝ (Fin n)`. -/
def vecOuterOp (u v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) v).smulRight u

@[simp]
theorem vecOuterOp_apply (u v w : EuclideanSpace ℝ (Fin n)) :
    vecOuterOp u v w = ⟪v, w⟫_ℝ • u := by
  rw [vecOuterOp, ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply]

theorem norm_vecOuterOp_le (u v : EuclideanSpace ℝ (Fin n)) :
    ‖vecOuterOp u v‖ ≤ ‖u‖ * ‖v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg u) (norm_nonneg v))
    fun w ↦ ?_
  rw [vecOuterOp_apply, norm_smul, Real.norm_eq_abs]
  calc |⟪v, w⟫_ℝ| * ‖u‖ ≤ (‖v‖ * ‖w‖) * ‖u‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm v w) (norm_nonneg u)
    _ = ‖u‖ * ‖v‖ * ‖w‖ := by ring

theorem continuous_vecOuterOp :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      vecOuterOp p.1 p.2) := by
  have hbilin : IsBoundedBilinearMap ℝ
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ vecOuterOp p.1 p.2) :=
    { add_left := fun u₁ u₂ v ↦ by
        ext w; simp [vecOuterOp_apply, smul_add]
      smul_left := fun c u v ↦ by
        ext w; rw [vecOuterOp_apply, smul_apply, vecOuterOp_apply, smul_comm]
      add_right := fun u v₁ v₂ ↦ by
        ext w; simp [vecOuterOp_apply, inner_add_left, add_smul]
      smul_right := fun c u v ↦ by
        ext w; simp [vecOuterOp_apply, real_inner_smul_left, mul_smul]
      bound := ⟨1, zero_lt_one, fun u v ↦ by simpa [one_mul] using norm_vecOuterOp_le u v⟩ }
  exact hbilin.continuous

variable {hn : 2 ≤ n} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
  {ρ : EuclideanSpace ℝ (Fin n) → ℝ}

/-- Global pointwise norm bound on a Hodge eigenfunction `Ψ_j`. -/
theorem norm_hodgeEigfun_le (H : HodgeEigenbasis hn Ω hΩ ρ) (j : H.idx)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖H.eigfun j x‖ ≤ H.polyBoundC 0 * (1 + H.eigval j) ^ (H.polyBoundDeg 0) := by
  have h := H.eigfun_iteratedFDeriv_le 0 j x
  rwa [norm_iteratedFDeriv_zero] at h

/-- Full tangential Hodge heat kernel
`K_t(x, y) = ∑'_j exp(-μ_j t) (Ψ_j(x) ⊗ Ψ_j(y))`. -/
def hodgeHeatKernel (H : HodgeEigenbasis hn Ω hΩ ρ) (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ∑' j : H.idx, Real.exp (-(H.eigval j) * t) • vecOuterOp (H.eigfun j x) (H.eigfun j y)

theorem hodgeHeatKernel_def (H : HodgeEigenbasis hn Ω hΩ ρ) (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    hodgeHeatKernel H t x y =
      ∑' j : H.idx, Real.exp (-(H.eigval j) * t) • vecOuterOp (H.eigfun j x) (H.eigfun j y) := by
  rw [hodgeHeatKernel]

/-- Finite-rank kernel of the `L²`-orthogonal projection onto the harmonic kernel `kerSet`. -/
def hodgeHarmonicProjKernel (H : HodgeEigenbasis hn Ω hΩ ρ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ∑ j ∈ H.kerSet, vecOuterOp (H.eigfun j x) (H.eigfun j y)

theorem hodgeHarmonicProjKernel_def (H : HodgeEigenbasis hn Ω hΩ ρ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    hodgeHarmonicProjKernel H x y =
      ∑ j ∈ H.kerSet, vecOuterOp (H.eigfun j x) (H.eigfun j y) := by
  rw [hodgeHarmonicProjKernel]

/-- Projected tangential Hodge heat kernel on the orthogonal complement of `kerSet`:
`K_t^⊥(x, y) = K_t(x, y) - P_harm(x, y)`. -/
def hodgeProjHeatKernel (H : HodgeEigenbasis hn Ω hΩ ρ) (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  hodgeHeatKernel H t x y - hodgeHarmonicProjKernel H x y

theorem hodgeProjHeatKernel_def (H : HodgeEigenbasis hn Ω hΩ ρ) (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    hodgeProjHeatKernel H t x y = hodgeHeatKernel H t x y - hodgeHarmonicProjKernel H x y := by
  rw [hodgeProjHeatKernel]

private lemma norm_hodgeKernelTerm_le (H : HodgeEigenbasis hn Ω hΩ ρ) (t : ℝ)
    (j : H.idx) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖Real.exp (-(H.eigval j) * t) • vecOuterOp (H.eigfun j x) (H.eigfun j y)‖ ≤
      (H.polyBoundC 0) ^ 2 *
        ((1 + H.eigval j) ^ (2 * H.polyBoundDeg 0) * Real.exp (-(H.eigval j) * t)) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h1 := norm_hodgeEigfun_le H j x
  have h2 := norm_hodgeEigfun_le H j y
  have h0 : 0 ≤ H.polyBoundC 0 * (1 + H.eigval j) ^ (H.polyBoundDeg 0) := by
    have := H.polyBoundC_nonneg 0; have := H.eigval_nonneg j; positivity
  calc Real.exp (-(H.eigval j) * t) * ‖vecOuterOp (H.eigfun j x) (H.eigfun j y)‖
      ≤ Real.exp (-(H.eigval j) * t) * (‖H.eigfun j x‖ * ‖H.eigfun j y‖) :=
        mul_le_mul_of_nonneg_left (norm_vecOuterOp_le _ _) (Real.exp_pos _).le
    _ ≤ Real.exp (-(H.eigval j) * t) *
          ((H.polyBoundC 0 * (1 + H.eigval j) ^ (H.polyBoundDeg 0)) *
            (H.polyBoundC 0 * (1 + H.eigval j) ^ (H.polyBoundDeg 0))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul h1 h2 (norm_nonneg _) h0) (Real.exp_pos _).le
    _ = (H.polyBoundC 0) ^ 2 *
          ((1 + H.eigval j) ^ (2 * H.polyBoundDeg 0) * Real.exp (-(H.eigval j) * t)) := by
        rw [two_mul, pow_add]; ring

theorem summable_hodgeHeatKernel_terms (H : HodgeEigenbasis hn Ω hΩ ρ) {t : ℝ} (ht : 0 < t)
    (x y : EuclideanSpace ℝ (Fin n)) :
    Summable (fun j : H.idx ↦
      Real.exp (-(H.eigval j) * t) • vecOuterOp (H.eigfun j x) (H.eigfun j y)) :=
  Summable.of_norm_bounded
    ((H.summable_poly_exp (2 * H.polyBoundDeg 0) ht).mul_left ((H.polyBoundC 0) ^ 2))
    fun j ↦ norm_hodgeKernelTerm_le H t j x y

private lemma continuous_vecOuterOp_comp {α : Type*} [TopologicalSpace α]
    {u v : α → EuclideanSpace ℝ (Fin n)} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun a ↦ vecOuterOp (u a) (v a)) := by
  rw [continuous_iff_continuousAt]
  intro a₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hsub : ∀ a, vecOuterOp (u a) (v a) - vecOuterOp (u a₀) (v a₀) =
      vecOuterOp (u a - u a₀) (v a) + vecOuterOp (u a₀) (v a - v a₀) := fun a ↦ by
    ext w
    simp only [sub_apply, add_apply, vecOuterOp_apply, inner_sub_left, smul_sub, sub_smul]
    abel_nf
  have hM : 0 < ‖v a₀‖ + 1 + ‖u a₀‖ := by positivity
  let δ : ℝ := min 1 (ε / (2 * (‖v a₀‖ + 1 + ‖u a₀‖)))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hu_ev : ∀ᶠ a in 𝓝 a₀, dist (u a) (u a₀) < δ :=
    Metric.tendsto_nhds.mp (hu.continuousAt (x := a₀)) δ hδ
  have hv_ev : ∀ᶠ a in 𝓝 a₀, dist (v a) (v a₀) < δ :=
    Metric.tendsto_nhds.mp (hv.continuousAt (x := a₀)) δ hδ
  filter_upwards [hu_ev, hv_ev] with a hua hva
  rw [dist_eq_norm, hsub a]
  have hva_le : ‖v a‖ ≤ ‖v a₀‖ + 1 := by
    have h1 : ‖v a - v a₀‖ ≤ 1 := by
      rw [← dist_eq_norm]; exact hva.le.trans (min_le_left _ _)
    have htri : ‖v a‖ ≤ ‖v a - v a₀‖ + ‖v a₀‖ := by
      simpa using norm_add_le (v a - v a₀) (v a₀)
    linarith
  have hδ2 : δ ≤ ε / (2 * (‖v a₀‖ + 1 + ‖u a₀‖)) := min_le_right _ _
  have hua' : ‖u a - u a₀‖ < δ := by rwa [← dist_eq_norm]
  have hva' : ‖v a - v a₀‖ < δ := by rwa [← dist_eq_norm]
  have h1 : ‖vecOuterOp (u a - u a₀) (v a)‖ ≤ ‖u a - u a₀‖ * (‖v a₀‖ + 1) :=
    (norm_vecOuterOp_le _ _).trans (mul_le_mul_of_nonneg_left hva_le (norm_nonneg _))
  have h2 : ‖vecOuterOp (u a₀) (v a - v a₀)‖ ≤ ‖u a₀‖ * ‖v a - v a₀‖ := norm_vecOuterOp_le _ _
  have h3 : ‖u a - u a₀‖ * (‖v a₀‖ + 1) + ‖u a₀‖ * ‖v a - v a₀‖ <
      δ * (‖v a₀‖ + 1 + ‖u a₀‖) := by
    have hlt1 : ‖u a - u a₀‖ * (‖v a₀‖ + 1) < δ * (‖v a₀‖ + 1) :=
      mul_lt_mul_of_pos_right hua' (by positivity)
    have hle2 : ‖u a₀‖ * ‖v a - v a₀‖ ≤ ‖u a₀‖ * δ :=
      mul_le_mul_of_nonneg_left hva'.le (norm_nonneg _)
    linarith
  have h4 : δ * (‖v a₀‖ + 1 + ‖u a₀‖) ≤ ε / 2 := by
    calc δ * (‖v a₀‖ + 1 + ‖u a₀‖)
        ≤ (ε / (2 * (‖v a₀‖ + 1 + ‖u a₀‖))) * (‖v a₀‖ + 1 + ‖u a₀‖) :=
          mul_le_mul_of_nonneg_right hδ2 hM.le
      _ = ε / 2 := by field_simp
  calc ‖vecOuterOp (u a - u a₀) (v a) + vecOuterOp (u a₀) (v a - v a₀)‖
      ≤ ‖vecOuterOp (u a - u a₀) (v a)‖ + ‖vecOuterOp (u a₀) (v a - v a₀)‖ := norm_add_le _ _
    _ ≤ ‖u a - u a₀‖ * (‖v a₀‖ + 1) + ‖u a₀‖ * ‖v a - v a₀‖ := add_le_add h1 h2
    _ < δ * (‖v a₀‖ + 1 + ‖u a₀‖) := h3
    _ ≤ ε / 2 := h4
    _ < ε := half_lt_self hε

theorem continuousOn_hodgeHeatKernel (H : HodgeEigenbasis hn Ω hΩ ρ) {t : ℝ} (ht : 0 < t) :
    ContinuousOn (Function.uncurry (hodgeHeatKernel H t))
      (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
        closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  have hfun : Function.uncurry (hodgeHeatKernel H t) =
      fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ∑' j : H.idx, Real.exp (-(H.eigval j) * t) • vecOuterOp (H.eigfun j p.1) (H.eigfun j p.2) :=
    funext fun p ↦ hodgeHeatKernel_def H t p.1 p.2
  rw [hfun]
  have hterm : ∀ j : H.idx,
      Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        Real.exp (-(H.eigval j) * t) • vecOuterOp (H.eigfun j p.1) (H.eigfun j p.2)) := fun j ↦ by
    have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        H.eigfun j p.1) := (H.eigfun_contDiff j).continuous.comp continuous_fst
    have h2 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        H.eigfun j p.2) := (H.eigfun_contDiff j).continuous.comp continuous_snd
    exact (continuous_vecOuterOp_comp h1 h2).const_smul (Real.exp (-(H.eigval j) * t))
  have hcont : Continuous
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ∑' j : H.idx,
          Real.exp (-(H.eigval j) * t) • vecOuterOp (H.eigfun j p.1) (H.eigfun j p.2)) :=
    continuous_tsum hterm
      ((H.summable_poly_exp (2 * H.polyBoundDeg 0) ht).mul_left ((H.polyBoundC 0) ^ 2))
      fun j p ↦ norm_hodgeKernelTerm_le H t j p.1 p.2
  exact hcont.continuousOn

private lemma continuous_sum_finset {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem continuousOn_hodgeHarmonicProjKernel (H : HodgeEigenbasis hn Ω hΩ ρ) :
    ContinuousOn (Function.uncurry (hodgeHarmonicProjKernel H))
      (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
        closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  have hfun : Function.uncurry (hodgeHarmonicProjKernel H) =
      fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ∑ j ∈ H.kerSet, vecOuterOp (H.eigfun j p.1) (H.eigfun j p.2) :=
    funext fun p ↦ hodgeHarmonicProjKernel_def H p.1 p.2
  rw [hfun]
  have hterm : ∀ j ∈ H.kerSet,
      Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        vecOuterOp (H.eigfun j p.1) (H.eigfun j p.2)) := fun j _ ↦ by
    have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        H.eigfun j p.1) := (H.eigfun_contDiff j).continuous.comp continuous_fst
    have h2 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        H.eigfun j p.2) := (H.eigfun_contDiff j).continuous.comp continuous_snd
    exact continuous_vecOuterOp_comp h1 h2
  have hcont : Continuous
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ∑ j ∈ H.kerSet, vecOuterOp (H.eigfun j p.1) (H.eigfun j p.2)) :=
    continuous_sum_finset H.kerSet _ hterm
  exact hcont.continuousOn

theorem continuousOn_hodgeProjHeatKernel (H : HodgeEigenbasis hn Ω hΩ ρ) {t : ℝ} (ht : 0 < t) :
    ContinuousOn (Function.uncurry (hodgeProjHeatKernel H t))
      (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
        closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  (continuousOn_hodgeHeatKernel H ht).sub (continuousOn_hodgeHarmonicProjKernel H)

theorem hodgeHeatKernel_eq_proj_add_harmonic (H : HodgeEigenbasis hn Ω hΩ ρ)
    (t : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    hodgeHeatKernel H t x y = hodgeProjHeatKernel H t x y + hodgeHarmonicProjKernel H x y := by
  rw [hodgeProjHeatKernel_def, sub_add_cancel]

/-- Pointwise large-time exponential decay of the projected Hodge heat kernel (`t ≥ 1`). -/
theorem exists_hodgeProjHeatKernel_largeTime_bound (H : HodgeEigenbasis hn Ω hΩ ρ) :
    ∃ C_L : ℝ, 0 ≤ C_L ∧ ∀ {t : ℝ}, 1 ≤ t →
      ∀ x y : EuclideanSpace ℝ (Fin n),
        ‖hodgeProjHeatKernel H t x y‖ ≤ C_L * Real.exp (-H.gap * t) := by
  classical
  have hs := H.summable_poly_exp (2 * H.polyBoundDeg 0) (by norm_num : (0 : ℝ) < 1 / 2)
  let C_L : ℝ := (H.polyBoundC 0) ^ 2 * Real.exp (H.gap / 2) *
    ∑' j : H.idx, (1 + H.eigval j) ^ (2 * H.polyBoundDeg 0) * Real.exp (-(H.eigval j) * (1 / 2))
  have htsum_nn : 0 ≤ ∑' j : H.idx,
      (1 + H.eigval j) ^ (2 * H.polyBoundDeg 0) * Real.exp (-(H.eigval j) * (1 / 2)) :=
    tsum_nonneg fun j ↦ by have := H.eigval_nonneg j; positivity
  refine ⟨C_L, by positivity, fun {t} ht1 x y ↦ ?_⟩
  have hht : 0 < t := by linarith
  have hproj_eq : hodgeProjHeatKernel H t x y =
      ∑' j : H.idx,
        if j ∈ H.kerSet then 0
        else Real.exp (-(H.eigval j) * t) • vecOuterOp (H.eigfun j x) (H.eigfun j y) := by
    rw [hodgeProjHeatKernel_def, hodgeHeatKernel_def, hodgeHarmonicProjKernel_def]
    let f : H.idx → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := fun j ↦
      Real.exp (-(H.eigval j) * t) • vecOuterOp (H.eigfun j x) (H.eigfun j y)
    have hf_sum : Summable f := summable_hodgeHeatKernel_terms H hht x y
    have hf_ker : Summable (fun j : H.idx ↦ if j ∈ H.kerSet then f j else 0) :=
      summable_of_ne_finset_zero (s := H.kerSet) fun j hj ↦ by simp [hj]
    have hf_perp : Summable (fun j : H.idx ↦ if j ∈ H.kerSet then 0 else f j) :=
      Summable.of_norm_bounded hf_sum.norm fun j ↦ by
        split_ifs <;> simp [norm_nonneg]
    have hsplit : (∑' j : H.idx, f j) =
        (∑' j : H.idx, if j ∈ H.kerSet then 0 else f j) +
          ∑' j : H.idx, if j ∈ H.kerSet then f j else 0 := by
      rw [← hf_perp.tsum_add hf_ker]
      refine tsum_congr fun j ↦ ?_
      split_ifs <;> simp
    have hker_eq : (∑' j : H.idx, if j ∈ H.kerSet then f j else 0) =
        ∑ j ∈ H.kerSet, vecOuterOp (H.eigfun j x) (H.eigfun j y) := by
      rw [tsum_eq_sum (s := H.kerSet) (fun j hj ↦ by simp [hj])]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [hj, ↓reduceIte, f, (H.mem_kerSet_iff j).mp hj, neg_zero, zero_mul, Real.exp_zero,
        one_smul]
    rw [hsplit, hker_eq, add_sub_cancel_right]
  rw [hproj_eq]
  have hterm_le : ∀ j : H.idx,
      ‖if j ∈ H.kerSet then (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
        else Real.exp (-(H.eigval j) * t) • vecOuterOp (H.eigfun j x) (H.eigfun j y)‖ ≤
      ((H.polyBoundC 0) ^ 2 * Real.exp (H.gap / 2) * Real.exp (-H.gap * t)) *
        ((1 + H.eigval j) ^ (2 * H.polyBoundDeg 0) * Real.exp (-(H.eigval j) * (1 / 2))) := by
    intro j
    by_cases hj : j ∈ H.kerSet
    · simp only [hj, ↓reduceIte, norm_zero]
      have := H.eigval_nonneg j; positivity
    · simp only [hj, ↓reduceIte]
      have hgap : H.gap ≤ H.eigval j := H.gap_le j hj
      have hexp_le : Real.exp (-(H.eigval j) * t) ≤
          Real.exp (H.gap / 2) * Real.exp (-H.gap * t) * Real.exp (-(H.eigval j) * (1 / 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith
      refine (norm_hodgeKernelTerm_le H t j x y).trans ?_
      have hnonneg : 0 ≤ (H.polyBoundC 0) ^ 2 * (1 + H.eigval j) ^ (2 * H.polyBoundDeg 0) := by
        have := H.eigval_nonneg j; positivity
      calc (H.polyBoundC 0) ^ 2 *
              ((1 + H.eigval j) ^ (2 * H.polyBoundDeg 0) * Real.exp (-(H.eigval j) * t))
          = ((H.polyBoundC 0) ^ 2 * (1 + H.eigval j) ^ (2 * H.polyBoundDeg 0)) *
              Real.exp (-(H.eigval j) * t) := by ring
        _ ≤ ((H.polyBoundC 0) ^ 2 * (1 + H.eigval j) ^ (2 * H.polyBoundDeg 0)) *
              (Real.exp (H.gap / 2) * Real.exp (-H.gap * t) *
                Real.exp (-(H.eigval j) * (1 / 2))) :=
            mul_le_mul_of_nonneg_left hexp_le hnonneg
        _ = ((H.polyBoundC 0) ^ 2 * Real.exp (H.gap / 2) * Real.exp (-H.gap * t)) *
              ((1 + H.eigval j) ^ (2 * H.polyBoundDeg 0) *
                Real.exp (-(H.eigval j) * (1 / 2))) := by ring
  have hs_rhs := hs.mul_left ((H.polyBoundC 0) ^ 2 * Real.exp (H.gap / 2) * Real.exp (-H.gap * t))
  have hs_lhs : Summable (fun j : H.idx ↦
      ‖if j ∈ H.kerSet then (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
        else Real.exp (-(H.eigval j) * t) • vecOuterOp (H.eigfun j x) (H.eigfun j y)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hs_rhs
  calc ‖∑' j : H.idx, if j ∈ H.kerSet then 0
          else Real.exp (-(H.eigval j) * t) • vecOuterOp (H.eigfun j x) (H.eigfun j y)‖
      ≤ ∑' j : H.idx, ‖if j ∈ H.kerSet then (0 : _ →L[ℝ] _)
          else Real.exp (-(H.eigval j) * t) • vecOuterOp (H.eigfun j x) (H.eigfun j y)‖ :=
        norm_tsum_le_tsum_norm hs_lhs
    _ ≤ ∑' j : H.idx,
          ((H.polyBoundC 0) ^ 2 * Real.exp (H.gap / 2) * Real.exp (-H.gap * t)) *
            ((1 + H.eigval j) ^ (2 * H.polyBoundDeg 0) * Real.exp (-(H.eigval j) * (1 / 2))) :=
        hs_lhs.tsum_le_tsum hterm_le hs_rhs
    _ = C_L * Real.exp (-H.gap * t) := by
        rw [tsum_mul_left]; dsimp only [C_L]; ring

/-- Uniform global pointwise bound on the finite-rank harmonic projection kernel. -/
theorem exists_hodgeHarmonicProjKernel_bound (H : HodgeEigenbasis hn Ω hΩ ρ) :
    ∃ C_k : ℝ, 0 ≤ C_k ∧ ∀ x y : EuclideanSpace ℝ (Fin n),
      ‖hodgeHarmonicProjKernel H x y‖ ≤ C_k := by
  let C_k : ℝ := (H.kerSet.card : ℝ) * (H.polyBoundC 0) ^ 2
  refine ⟨C_k, by positivity, fun x y ↦ ?_⟩
  rw [hodgeHarmonicProjKernel_def]
  calc ‖∑ j ∈ H.kerSet, vecOuterOp (H.eigfun j x) (H.eigfun j y)‖
      ≤ ∑ j ∈ H.kerSet, ‖vecOuterOp (H.eigfun j x) (H.eigfun j y)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ H.kerSet, (H.polyBoundC 0) ^ 2 := Finset.sum_le_sum fun j hj ↦ by
        have h0 : H.eigval j = 0 := (H.mem_kerSet_iff j).mp hj
        have h1 : ‖H.eigfun j x‖ ≤ H.polyBoundC 0 := by
          simpa [h0] using norm_hodgeEigfun_le H j x
        have h2 : ‖H.eigfun j y‖ ≤ H.polyBoundC 0 := by
          simpa [h0] using norm_hodgeEigfun_le H j y
        calc ‖vecOuterOp (H.eigfun j x) (H.eigfun j y)‖
            ≤ ‖H.eigfun j x‖ * ‖H.eigfun j y‖ := norm_vecOuterOp_le _ _
          _ ≤ H.polyBoundC 0 * H.polyBoundC 0 :=
              mul_le_mul h1 h2 (norm_nonneg _) (H.polyBoundC_nonneg 0)
          _ = (H.polyBoundC 0) ^ 2 := (sq _).symm
    _ = C_k := by simp [C_k]

end HodgeKernels

/-! ### Section 2: Vector Heat, Harmonic Projection, and Gradient-Propagator Operators -/

section HodgeOperators

variable {n : ℕ} {hn : 2 ≤ n} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
  {ρ : EuclideanSpace ℝ (Fin n) → ℝ}

/-- Full tangential Hodge vector heat operator `e^{t Δ₁} : L^q(Ω; ℝⁿ) →L[ℝ] L^p(Ω; ℝⁿ)`
(`0` for `t ≤ 0`). -/
def hodgeHeatOp (H : HodgeEigenbasis hn Ω hΩ ρ)
    (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)] (t : ℝ) :
    Lp (EuclideanSpace ℝ (Fin n)) q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin n)) p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  if ht : 0 < t then
    continuousKernelOpLp hΩ.isBounded q p (hodgeHeatKernel H t)
      (continuousOn_hodgeHeatKernel H ht)
  else 0

theorem hodgeHeatOp_def (H : HodgeEigenbasis hn Ω hΩ ρ)
    (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)] (t : ℝ) :
    hodgeHeatOp H q p t =
      if ht : 0 < t then
        continuousKernelOpLp hΩ.isBounded q p (hodgeHeatKernel H t)
          (continuousOn_hodgeHeatKernel H ht)
      else 0 := by
  rw [hodgeHeatOp]

/-- Finite-rank `L²`-orthogonal projection onto the harmonic kernel, viewed on
`L^q(Ω; ℝⁿ) →L[ℝ] L^p(Ω; ℝⁿ)`. -/
def hodgeHarmonicProjOp (H : HodgeEigenbasis hn Ω hΩ ρ)
    (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)] :
    Lp (EuclideanSpace ℝ (Fin n)) q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin n)) p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  continuousKernelOpLp hΩ.isBounded q p (hodgeHarmonicProjKernel H)
    (continuousOn_hodgeHarmonicProjKernel H)

theorem hodgeHarmonicProjOp_def (H : HodgeEigenbasis hn Ω hΩ ρ)
    (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)] :
    hodgeHarmonicProjOp H q p =
      continuousKernelOpLp hΩ.isBounded q p (hodgeHarmonicProjKernel H)
        (continuousOn_hodgeHarmonicProjKernel H) := by
  rw [hodgeHarmonicProjOp]

/-- Projected tangential Hodge gradient-propagator family `gradPropOp` on
`L^q(Ω; ℝⁿ) →L[ℝ] L^p(Ω; ℝⁿ)`: the projected Hodge heat semigroup for `t > 0`, the identity at
`t = 0` when `q = p`, and `0` otherwise. -/
def hodgeGradPropOp (H : HodgeEigenbasis hn Ω hΩ ρ)
    (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)] (t : ℝ) :
    Lp (EuclideanSpace ℝ (Fin n)) q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin n)) p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  if ht : 0 < t then
    continuousKernelOpLp hΩ.isBounded q p (hodgeProjHeatKernel H t)
      (continuousOn_hodgeProjHeatKernel H ht)
  else if hqp : q = p then
    hqp ▸ ContinuousLinearMap.id ℝ _
  else 0

theorem hodgeGradPropOp_def (H : HodgeEigenbasis hn Ω hΩ ρ)
    (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)] (t : ℝ) :
    hodgeGradPropOp H q p t =
      if ht : 0 < t then
        continuousKernelOpLp hΩ.isBounded q p (hodgeProjHeatKernel H t)
          (continuousOn_hodgeProjHeatKernel H ht)
      else if hqp : q = p then
        hqp ▸ ContinuousLinearMap.id ℝ _
      else 0 := by
  rw [hodgeGradPropOp]

@[simp]
theorem hodgeGradPropOp_zero_self (H : HodgeEigenbasis hn Ω hΩ ρ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    hodgeGradPropOp H p p 0 = ContinuousLinearMap.id ℝ _ := by
  rw [hodgeGradPropOp_def, dite_eq_right (lt_irrefl (0 : ℝ)), dite_eq_left rfl]

/-- For every `t > 0`, the projected gradient propagator equals the full Hodge vector heat
operator minus the finite-rank harmonic kernel projection. -/
theorem hodgeGradPropOp_eq_sub_harmonic (H : HodgeEigenbasis hn Ω hΩ ρ)
    (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)] {t : ℝ} (ht : 0 < t)
    (V : Lp (EuclideanSpace ℝ (Fin n)) q
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    hodgeGradPropOp H q p t V = hodgeHeatOp H q p t V - hodgeHarmonicProjOp H q p V := by
  let SΩ : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set _)
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict SΩ
  rw [hodgeGradPropOp_def, dite_eq_left ht, hodgeHeatOp_def, dite_eq_left ht,
    hodgeHarmonicProjOp_def, Lp.ext_iff]
  refine (continuousKernelOpLp_ae_eq hΩ.isBounded q p _ _ V).trans ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_sub _ _).symm
  filter_upwards [continuousKernelOpLp_ae_eq hΩ.isBounded q p (hodgeHeatKernel H t)
      (continuousOn_hodgeHeatKernel H ht) V,
    continuousKernelOpLp_ae_eq hΩ.isBounded q p (hodgeHarmonicProjKernel H)
      (continuousOn_hodgeHarmonicProjKernel H) V,
    ae_restrict_mem Ω.isOpen.measurableSet] with x hfull hharm hx
  rw [Pi.sub_apply, hfull, hharm, continuousKernelEval_def, continuousKernelEval_def,
    continuousKernelEval_def]
  have h1 := integrable_continuousKernel_apply hΩ.isBounded
    (continuousOn_hodgeProjHeatKernel H ht) V (subset_closure hx)
  have h2 := integrable_continuousKernel_apply hΩ.isBounded
    (continuousOn_hodgeHarmonicProjKernel H) V (subset_closure hx)
  have hadd : ∫ y in SΩ, hodgeHeatKernel H t x y (V y) =
      (∫ y in SΩ, hodgeProjHeatKernel H t x y (V y)) +
        ∫ y in SΩ, hodgeHarmonicProjKernel H x y (V y) := by
    rw [← integral_add h1 h2]
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun y _ ↦ ?_
    rw [hodgeHeatKernel_eq_proj_add_harmonic H t x y, add_apply]
  rw [hadd, add_sub_cancel_right]

/-- Large-time exponential dispersive decay (`t ≥ 1`, all `1 ≤ q ≤ p ≤ ∞`) for
`hodgeGradPropOp`. -/
theorem exists_norm_hodgeGradPropOp_largeTime (H : HodgeEigenbasis hn Ω hΩ ρ) :
    ∃ C_L : ℝ, 0 < C_L ∧
      ∀ (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)], q ≤ p → ∀ {t : ℝ}, 1 ≤ t →
        ∀ V : Lp (EuclideanSpace ℝ (Fin n)) q
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
          ‖hodgeGradPropOp H q p t V‖ ≤ C_L * Real.exp (-H.gap * t) * ‖V‖ := by
  obtain ⟨C₀, hC₀_nn, hK⟩ := exists_hodgeProjHeatKernel_largeTime_bound H
  let V_Ω : ℝ := volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))
  let C_L : ℝ := max 1 V_Ω * C₀ + 1
  have hCL_pos : 0 < C_L := by
    have : 0 ≤ max 1 V_Ω * C₀ := mul_nonneg (zero_le_one.trans (le_max_left 1 V_Ω)) hC₀_nn
    dsimp only [C_L]; linarith
  refine ⟨C_L, hCL_pos, fun q p _ _ hqp {t} ht1 V ↦ ?_⟩
  have ht : 0 < t := by linarith
  rw [hodgeGradPropOp_def, dite_eq_left ht]
  have hbd := norm_continuousKernelOpLp_le_of_pointwise hΩ.isBounded hqp (hodgeProjHeatKernel H t)
    (continuousOn_hodgeProjHeatKernel H ht) (M := C₀ * Real.exp (-H.gap * t)) (by positivity)
    (fun x _ y _ ↦ hK ht1 x y) V
  refine hbd.trans ?_
  have hcoef : max 1 V_Ω * (C₀ * Real.exp (-H.gap * t)) ≤ C_L * Real.exp (-H.gap * t) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by dsimp only [C_L]; linarith) (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_right hcoef (norm_nonneg V)

/-- Uniform `L^q → L^p` bound (`1 ≤ q ≤ p ≤ ∞`) for the finite-rank harmonic projection
operator. -/
theorem exists_norm_hodgeHarmonicProjOp_bound (H : HodgeEigenbasis hn Ω hΩ ρ) :
    ∃ C_k : ℝ, 0 ≤ C_k ∧
      ∀ (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)], q ≤ p →
        ∀ V : Lp (EuclideanSpace ℝ (Fin n)) q
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
          ‖hodgeHarmonicProjOp H q p V‖ ≤ C_k * ‖V‖ := by
  obtain ⟨C₀, hC₀_nn, hK⟩ := exists_hodgeHarmonicProjKernel_bound H
  let V_Ω : ℝ := volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))
  refine ⟨max 1 V_Ω * C₀, mul_nonneg (zero_le_one.trans (le_max_left 1 V_Ω)) hC₀_nn,
    fun q p _ _ hqp V ↦ ?_⟩
  rw [hodgeHarmonicProjOp_def]
  exact norm_continuousKernelOpLp_le_of_pointwise hΩ.isBounded hqp (hodgeHarmonicProjKernel H)
    (continuousOn_hodgeHarmonicProjKernel H) hC₀_nn (fun x _ y _ ↦ hK x y) V

/-- The index type of a Hodge eigenbasis is countable (since `∑ (1 + μ_j)^{-m} < ∞`). -/
theorem countable_hodgeIdx (H : HodgeEigenbasis hn Ω hΩ ρ) : Countable H.idx := by
  have hsupp : Function.support (fun j : H.idx ↦ (1 + H.eigval j)⁻¹ ^ H.traceOrder) = Set.univ := by
    ext j
    simp only [Function.mem_support, ne_eq, Set.mem_univ, iff_true]
    have h1 : 0 < 1 + H.eigval j := by linarith [H.eigval_nonneg j]
    exact (pow_pos (inv_pos.mpr h1) _).ne'
  have hcnt := H.summable_inv_pow.countable_support
  rw [hsupp] at hcnt
  exact Set.countable_univ_iff.mp hcnt

private lemma integral_tsum_of_countable {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Countable ι]
    {f : ι → α → E} (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (hf' : (∑' i, ∫⁻ a, ‖f i a‖ₑ ∂μ) ≠ ⊤) :
    ∫ a, ∑' i, f i a ∂μ = ∑' i, ∫ a, f i a ∂μ :=
  integral_tsum hf hf'

/-- Exact spectral action of `hodgeHeatOp` on finite linear combinations of Hodge eigenfunctions. -/
theorem hodgeHeatOp_finiteSum_ae (H : HodgeEigenbasis hn Ω hΩ ρ)
    (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)] {t : ℝ} (ht : 0 < t)
    (F : Finset H.idx) (c : H.idx → ℝ)
    {V₀ : Lp (EuclideanSpace ℝ (Fin n)) q
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hV₀ : (V₀ : _ → EuclideanSpace ℝ (Fin n))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
        fun x ↦ ∑ j ∈ F, c j • H.eigfun j x) :
    (hodgeHeatOp H q p t V₀ : _ → EuclideanSpace ℝ (Fin n))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ ∑ j ∈ F, (c j * Real.exp (-(H.eigval j) * t)) • H.eigfun j x := by
  classical
  let SΩ : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set _)
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict SΩ
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  rw [hodgeHeatOp_def, dite_eq_left ht]
  refine (continuousKernelOpLp_ae_eq hΩ.isBounded q p _ _ V₀).trans ?_
  let f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ ∑ k ∈ F, c k • H.eigfun k y
  have hf₀_cont : Continuous f₀ :=
    continuous_sum_finset F (fun k y ↦ c k • H.eigfun k y) fun k _ ↦
      (continuous_const_smul (c k)).comp (H.eigfun_contDiff k).continuous
  obtain ⟨M₀, hM₀⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hf₀_cont.continuousOn
  have hM₀_nn : 0 ≤ max 0 M₀ := le_max_left 0 M₀
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x _
  rw [continuousKernelEval_def]
  have hcongr : ∫ y in SΩ, hodgeHeatKernel H t x y (V₀ y) =
      ∫ y in SΩ, hodgeHeatKernel H t x y (f₀ y) :=
    integral_congr_ae (hV₀.mono fun y hy ↦ by dsimp only [f₀]; rw [hy])
  rw [hcongr]
  let g : H.idx → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun j y ↦
    (Real.exp (-(H.eigval j) * t) • vecOuterOp (H.eigfun j x) (H.eigfun j y)) (f₀ y)
  have hker_eval : ∀ y, hodgeHeatKernel H t x y (f₀ y) = ∑' j : H.idx, g j y := fun y ↦ by
    rw [hodgeHeatKernel_def]
    exact ((ContinuousLinearMap.apply ℝ _ (f₀ y)).map_tsum
      (summable_hodgeHeatKernel_terms H ht x y))
  simp_rw [hker_eval]
  have hg_eq : ∀ j y, g j y =
      (Real.exp (-(H.eigval j) * t) * ⟪H.eigfun j y, f₀ y⟫_ℝ) • H.eigfun j x := fun j y ↦ by
    simp only [g, smul_apply, vecOuterOp_apply, smul_smul]
  have hg_meas : ∀ j : H.idx, AEStronglyMeasurable (g j) μ := fun j ↦ by
    have hgj : g j = fun y ↦
        (Real.exp (-(H.eigval j) * t) * ⟪H.eigfun j y, f₀ y⟫_ℝ) • H.eigfun j x :=
      funext (hg_eq j)
    rw [hgj]
    have hcont_g : Continuous (fun y ↦
        (Real.exp (-(H.eigval j) * t) * ⟪H.eigfun j y, f₀ y⟫_ℝ) • H.eigfun j x) :=
      ((continuous_const_mul (Real.exp (-(H.eigval j) * t))).comp
        ((H.eigfun_contDiff j).continuous.inner hf₀_cont)).smul continuous_const
    exact hcont_g.aestronglyMeasurable
  have hg_lint : ∀ j : H.idx, ∫⁻ y, ‖g j y‖ₑ ∂μ ≤
      ENNReal.ofReal (volume.real SΩ * max 0 M₀ * (H.polyBoundC 0) ^ 2 *
        ((1 + H.eigval j) ^ (2 * H.polyBoundDeg 0) * Real.exp (-(H.eigval j) * t))) := by
    intro j
    have hbd_j : ∀ᵐ y ∂μ, ‖g j y‖ₑ ≤ ENNReal.ofReal (max 0 M₀ * (H.polyBoundC 0) ^ 2 *
        ((1 + H.eigval j) ^ (2 * H.polyBoundDeg 0) * Real.exp (-(H.eigval j) * t))) := by
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have hf₀_y : ‖f₀ y‖ ≤ max 0 M₀ := (hM₀ y (subset_closure hy)).trans (le_max_right 0 M₀)
      calc ‖g j y‖
          ≤ ‖Real.exp (-(H.eigval j) * t) • vecOuterOp (H.eigfun j x) (H.eigfun j y)‖ *
              ‖f₀ y‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ((H.polyBoundC 0) ^ 2 *
              ((1 + H.eigval j) ^ (2 * H.polyBoundDeg 0) * Real.exp (-(H.eigval j) * t))) *
              max 0 M₀ :=
            mul_le_mul (norm_hodgeKernelTerm_le H t j x y) hf₀_y (norm_nonneg _) (by
              have := H.eigval_nonneg j; positivity)
        _ = max 0 M₀ * (H.polyBoundC 0) ^ 2 *
              ((1 + H.eigval j) ^ (2 * H.polyBoundDeg 0) * Real.exp (-(H.eigval j) * t)) := by
            ring
    refine (lintegral_mono_ae hbd_j).trans ?_
    rw [lintegral_const, Measure.restrict_apply_univ,
      show volume SΩ = ENNReal.ofReal (volume.real SΩ) from
        (ENNReal.ofReal_toReal hΩ.isBounded.measure_lt_top.ne).symm,
      ← ENNReal.ofReal_mul (by have := H.eigval_nonneg j; positivity)]
    exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)
  have htsum_ne : (∑' j : H.idx, ∫⁻ y, ‖g j y‖ₑ ∂μ) ≠ ⊤ := by
    have hsum_r := (H.summable_poly_exp (2 * H.polyBoundDeg 0) ht).mul_left
      (volume.real SΩ * max 0 M₀ * (H.polyBoundC 0) ^ 2)
    have hle : (∑' j : H.idx, ∫⁻ y, ‖g j y‖ₑ ∂μ) ≤
        ENNReal.ofReal (∑' j : H.idx,
          (volume.real SΩ * max 0 M₀ * (H.polyBoundC 0) ^ 2) *
            ((1 + H.eigval j) ^ (2 * H.polyBoundDeg 0) * Real.exp (-(H.eigval j) * t))) := by
      rw [ENNReal.ofReal_tsum_of_nonneg
        (fun j ↦ by have := H.eigval_nonneg j; positivity) hsum_r]
      exact tsum_le_tsum hg_lint
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  change ∫ y, ∑' j : H.idx, g j y ∂μ = _
  rw [@integral_tsum_of_countable _ H.idx _ _ μ _ _ (countable_hodgeIdx H) g hg_meas htsum_ne]
  have hterm_int : ∀ j : H.idx, ∫ y, g j y ∂μ =
      if j ∈ F then (c j * Real.exp (-(H.eigval j) * t)) • H.eigfun j x else 0 := by
    intro j
    simp_rw [hg_eq j]
    rw [integral_smul_const, integral_const_mul]
    have hinner : ∫ y in SΩ, ⟪H.eigfun j y, f₀ y⟫_ℝ = if j ∈ F then c j else 0 := by
      have hsum_in : ∀ y, ⟪H.eigfun j y, f₀ y⟫_ℝ =
          ∑ k ∈ F, c k * ⟪H.eigfun j y, H.eigfun k y⟫_ℝ := fun y ↦ by
        dsimp only [f₀]
        rw [inner_sum]
        exact Finset.sum_congr rfl fun k _ ↦ real_inner_smul_right _ _ _
      simp_rw [hsum_in]
      rw [integral_finsetSum F fun k _ ↦
        ((continuous_const.mul ((H.eigfun_contDiff j).continuous.inner
          (H.eigfun_contDiff k).continuous)).continuousOn.integrableOn_compact
            hΩ.isCompact_closure).mono_set subset_closure]
      have hcoord : ∀ k ∈ F, ∫ y in SΩ, c k * ⟪H.eigfun j y, H.eigfun k y⟫_ℝ =
          if k = j then c j else 0 := fun k _ ↦ by
        rw [integral_const_mul]
        by_cases hkj : k = j
        · subst hkj; dsimp only [SΩ]; rw [H.eigfun_inner_self, mul_one]; simp
        · dsimp only [SΩ]; rw [H.eigfun_inner_ne (Ne.symm hkj), mul_zero]; simp [hkj]
      rw [Finset.sum_congr rfl hcoord, Finset.sum_ite_eq']
    rw [hinner]
    split_ifs <;> simp [mul_comm]
  simp_rw [hterm_int]
  rw [tsum_eq_sum (s := F) (fun j hj ↦ by simp [hj])]
  exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]

end HodgeOperators

/-! ### Section 3: Parabolic Bochner Comparison and Short-Time Bounds on Finite Sums -/

section BochnerShortTime

variable {n : ℕ} {hn : 2 ≤ n} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {hΩ : IsSmoothConnectedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
  {ρ : EuclideanSpace ℝ (Fin n) → ℝ}

private lemma laplacian_hodgeEigfun (H : HodgeEigenbasis hn Ω hΩ.isSmoothBoundedDomain ρ)
    (j : H.idx) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    Laplacian.laplacian (H.eigfun j) x = (-(H.eigval j)) • H.eigfun j x := by
  ext i
  have hproj := ((H.eigfun_contDiff j).of_le (by simp)).contDiffAt (x := x)
    |>.laplacian_CLM_comp_left (l := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
  change (⇑(EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ∘
    Laplacian.laplacian (H.eigfun j)) x = _
  rw [← hproj]
  exact H.eigfun_laplacian j i x hx

private lemma laplacian_finset_sum_vec {ι : Type*} (F : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hf : ∀ j ∈ F, ContDiff ℝ 2 (f j)) (x : EuclideanSpace ℝ (Fin n)) :
    Laplacian.laplacian (fun y ↦ ∑ j ∈ F, f j y) x = ∑ j ∈ F, Laplacian.laplacian (f j) x := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    let z0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun _ ↦ 0
    have hz0 : ContDiffAt ℝ 2 z0 x := contDiffAt_const
    have h0 := hz0.laplacian_add hz0
    have hadd : z0 + z0 = z0 := funext fun _ ↦ add_zero 0
    rw [hadd] at h0
    have hsub := congrArg (· - Laplacian.laplacian z0 x) h0
    simp only [sub_self, add_sub_cancel_right] at hsub
    exact hsub.symm
  | insert a s ha ih =>
    have hfa : ContDiff ℝ 2 (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ContDiff ℝ 2 (fun y ↦ ∑ j ∈ s, f j y) :=
      ContDiff.sum fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hfun : (fun y ↦ ∑ j ∈ insert a s, f j y) = f a + fun y ↦ ∑ j ∈ s, f j y :=
      funext fun y ↦ Finset.sum_insert ha
    rw [hfun, (hfa.contDiffAt (x := x)).laplacian_add (hfs.contDiffAt (x := x)),
      Finset.sum_insert ha, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Parabolic Bochner comparison for any finite Hodge eigenfunction heat solution on
`0 < t ≤ 1`. -/
private theorem exists_hodgeFiniteSum_bochner_pointwise
    (S : NeumannEigenbasis hn Ω hΩ ρ) (H : HodgeEigenbasis hn Ω hΩ.isSmoothBoundedDomain ρ)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_neg : ∀ x ∈ (closure (Ω : Set _))ᶜ, ρ x < 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1) :
    ∃ C_B : ℝ, 0 < C_B ∧
      ∀ (F : Finset H.idx) (c : H.idx → ℝ)
        (g₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))),
        ((g₀ : _ → ℝ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
          fun y ↦ ‖∑ j ∈ F, c j • H.eigfun j y‖ ^ 2) →
        ∀ {t : ℝ}, 0 < t → t ≤ 1 → ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖∑ j ∈ F, (c j * Real.exp (-(H.eigval j) * t)) • H.eigfun j x‖ ^ 2 ≤
            C_B * neumannHeatSemigroup S g₀ t x := by
  let SΩ : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set _)
  obtain ⟨κ, ψ, M_ψ, α, _, hMψ_ge1, hα_nn, hψ_cd, hκ_bd, hψ_bd, hψ_bc, hα_bd⟩ :=
    exists_bochner_barrier hΩ.isSmoothBoundedDomain hρ_cd hρ_pos hρ_zero hρ_norm
  refine ⟨Real.exp α * M_ψ, by positivity, fun F c g₀ hg₀ {t} ht ht1 x hx ↦ ?_⟩
  let V : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) :=
    fun y s ↦ ∑ j ∈ F, (c j * Real.exp (-(H.eigval j) * s)) • H.eigfun j y
  let f₀_fn : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ M_ψ * ‖V y 0‖ ^ 2
  have hV_joint_cd : ContDiff ℝ ∞ (Function.uncurry V) :=
    ContDiff.sum fun j _ ↦
      (contDiff_const.mul ((contDiff_const.mul contDiff_snd).exp)).smul
        ((H.eigfun_contDiff j).comp contDiff_fst)
  have hV_space_cd : ∀ s : ℝ, ContDiff ℝ ∞ (fun y ↦ V y s) := fun s ↦
    ContDiff.sum fun j _ ↦ (H.eigfun_contDiff j).const_smul (c j * Real.exp (-(H.eigval j) * s))
  have hf₀_cont : Continuous f₀_fn :=
    continuous_const.mul ((hV_space_cd 0).continuous.norm.pow 2)
  have hf₀_ae : ((M_ψ • g₀ : Lp ℝ 2 (volume.restrict SΩ)) : _ → ℝ)
      =ᵐ[volume.restrict SΩ] f₀_fn := by
    filter_upwards [Lp.coeFn_smul M_ψ g₀, hg₀] with y hsm hgy
    rw [hsm, Pi.smul_apply, smul_eq_mul, hgy]
    simp [f₀_fn, V]
  let u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun y s ↦ if 0 < s then neumannHeatSemigroup S (M_ψ • g₀) s y else f₀_fn y
  have hV_tan : ∀ y ∈ frontier SΩ, ∀ s : ℝ, ⟪V y s, gradient ρ y⟫_ℝ = 0 := fun y hy s ↦ by
    dsimp only [V]
    rw [sum_inner]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [real_inner_smul_left, H.eigfun_tan j y hy, mul_zero]
  have hcmp := bochner_barrier_parabolic_le hn hΩ.isSmoothBoundedDomain hρ_cd hρ_pos hρ_zero
    hρ_neg hρ_norm hψ_cd hκ_bd (fun y hy ↦ (hψ_bd y hy).1) hψ_bc hα_bd ht
    (V := V) (u := u)
    (hV_joint_cd.continuous.continuousOn)
    ((continuousOn_neumannHeatSemigroup_closure S hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm
      hf₀_cont.continuousOn hf₀_ae).mono (Set.prod_mono Subset.rfl fun s hs ↦ hs.1))
    (fun y _ s _ ↦ (hV_joint_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp) s)
    (fun y _ s hs ↦ by
      have h1 : DifferentiableAt ℝ (fun r ↦ neumannHeatSemigroup S (M_ψ • g₀) r y) s :=
        (hasDerivAt_neumannHeatSemigroup S (M_ψ • g₀) hs.1 y).differentiableAt
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hs.1] with r hr
      simp [u, show 0 < r from hr])
    (fun s _ y _ ↦ ((hV_space_cd s).of_le (by simp)).contDiffAt)
    (fun s hs y _ ↦ by
      have h1 : ContDiffAt ℝ 2 (neumannHeatSemigroup S (M_ψ • g₀) s) y :=
        ((contDiff_neumannHeatSemigroup_space S (M_ψ • g₀) hs.1).of_le (by simp)).contDiffAt
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by simp [u, hs.1]))
    (fun s _ y _ ↦ (hV_space_cd s).differentiable (by simp) y)
    (fun s hs y _ ↦ by
      have h1 : DifferentiableAt ℝ (neumannHeatSemigroup S (M_ψ • g₀) s) y :=
        (contDiff_neumannHeatSemigroup_space S (M_ψ • g₀) hs.1).differentiable (by simp) y
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by simp [u, hs.1]))
    (fun y hy s _ ↦ by
      have hderiv : HasDerivAt (V y)
          (∑ j ∈ F, (-(H.eigval j) * (c j * Real.exp (-(H.eigval j) * s))) • H.eigfun j y) s := by
        refine HasDerivAt.fun_sum fun j _ ↦ ?_
        have hd1 : HasDerivAt (fun r ↦ -(H.eigval j) * r) (-(H.eigval j)) s := by
          simpa using (hasDerivAt_id s).const_mul (-(H.eigval j))
        have hd2 : HasDerivAt (fun r ↦ c j * Real.exp (-(H.eigval j) * r))
            (-(H.eigval j) * (c j * Real.exp (-(H.eigval j) * s))) s := by
          have := (hd1.exp).const_mul (c j)
          refine this.congr_deriv ?_; ring
        exact hd2.smul_const (H.eigfun j y)
      rw [hderiv.deriv]
      dsimp only [V]
      rw [laplacian_finset_sum_vec F
        (fun j z ↦ (c j * Real.exp (-(H.eigval j) * s)) • H.eigfun j z)
        (fun j _ ↦ ((H.eigfun_contDiff j).const_smul _).of_le (by simp))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      symm
      have hlap_smul := ((H.eigfun_contDiff j).of_le (by simp)).contDiffAt (x := y)
        |>.laplacian_CLM_comp_left
          (l := (c j * Real.exp (-(H.eigval j) * s)) •
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
      change Laplacian.laplacian
        (⇑((c j * Real.exp (-(H.eigval j) * s)) •
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) ∘ H.eigfun j) y = _
      rw [hlap_smul]
      change (c j * Real.exp (-(H.eigval j) * s)) • Laplacian.laplacian (H.eigfun j) y = _
      rw [laplacian_hodgeEigfun (hΩ := hΩ) H j (subset_closure hy), smul_smul, mul_comm])
    (fun y hy s hs ↦ by
      have hu_eq : ∀ z, u z s = neumannHeatSemigroup S (M_ψ • g₀) s z := fun z ↦ by simp [u, hs.1]
      have hderiv_eq : deriv (u y) s = deriv (fun r ↦ neumannHeatSemigroup S (M_ψ • g₀) r y) s := by
        refine Filter.EventuallyEq.deriv_eq ?_
        filter_upwards [Ioi_mem_nhds hs.1] with r hr
        simp [u, show 0 < r from hr]
      rw [show (fun z ↦ u z s) = neumannHeatSemigroup S (M_ψ • g₀) s from funext hu_eq,
        hderiv_eq, deriv_neumannHeatSemigroup_eq_laplacian S (M_ψ • g₀) hs.1 (subset_closure hy)])
    (fun y hy s _ ↦ hV_tan y hy s)
    (fun y hy s _ ↦ by
      have htan_d := tangential_deriv_inner_grad_eq_zero hn hΩ.isSmoothBoundedDomain hρ_cd hρ_pos
        hρ_zero hρ_neg hρ_norm hy (hV_tan y hy s) ((hV_space_cd s).differentiable (by simp) y)
        (fun z hz ↦ hV_tan z hz s)
      have hfd_V : fderiv ℝ (fun z ↦ V z s) y =
          ∑ j ∈ F, (c j * Real.exp (-(H.eigval j) * s)) • fderiv ℝ (H.eigfun j) y := by
        have h1 : HasFDerivAt (fun z ↦ V z s)
            (∑ j ∈ F, (c j * Real.exp (-(H.eigval j) * s)) • fderiv ℝ (H.eigfun j) y) y :=
          HasFDerivAt.fun_sum fun j _ ↦ by
            change HasFDerivAt
              ((c j * Real.exp (-(H.eigval j) * s)) • H.eigfun j)
              ((c j * Real.exp (-(H.eigval j) * s)) • fderiv ℝ (H.eigfun j) y) y
            exact (((H.eigfun_contDiff j).differentiable (by simp) y).hasFDerivAt).const_smul
              (c j * Real.exp (-(H.eigval j) * s))
        exact h1.fderiv
      have hhodge_sum :
          ⟪fderiv ℝ (fun z ↦ V z s) y (gradient ρ y) +
            fderiv ℝ (gradient ρ) y (V y s), V y s⟫_ℝ = 0 := by
        rw [hfd_V, sum_apply]
        have hmap_V : fderiv ℝ (gradient ρ) y (V y s) =
            ∑ j ∈ F, (c j * Real.exp (-(H.eigval j) * s)) •
              fderiv ℝ (gradient ρ) y (H.eigfun j y) := by
          dsimp only [V]
          rw [map_sum]
          exact Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _
        rw [hmap_V, ← Finset.sum_add_distrib, sum_inner]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [smul_apply, ← smul_add, real_inner_smul_left,
          H.eigfun_hodge_bc j y hy (V y s) (hV_tan y hy s), mul_zero]
      rw [inner_add_left, real_inner_comm (V y s) (fderiv ℝ (gradient ρ) y (V y s))] at hhodge_sum
      linarith)
    (fun y hy s hs ↦ by
      have hu_eq : (fun z ↦ u z s) = neumannHeatSemigroup S (M_ψ • g₀) s :=
        funext fun z ↦ by simp [u, hs.1]
      rw [hu_eq, neumann_neumannHeatSemigroup S (M_ψ • g₀) hs.1 hy])
    (fun y hy ↦ by
      have h0 : u y 0 = M_ψ * ‖V y 0‖ ^ 2 := by simp [u, f₀_fn]
      rw [h0]
      exact mul_le_mul_of_nonneg_right (hψ_bd y hy).2 (sq_nonneg _))
    x hx t ⟨ht.le, le_rfl⟩
  have hu_t : u x t = M_ψ * neumannHeatSemigroup S g₀ t x := by
    simp only [u, ht, ↓reduceIte]
    exact neumannHeatSemigroup_smul S M_ψ g₀ t x
  rw [hu_t] at hcmp
  have h1 : Real.exp (-α) * ‖V x t‖ ^ 2 ≤ M_ψ * neumannHeatSemigroup S g₀ t x := by
    have hexp : Real.exp (-α) ≤ Real.exp (-α * t) := Real.exp_le_exp.mpr (by nlinarith)
    have hψ1 : 1 ≤ ψ x := (hψ_bd x hx).1
    calc Real.exp (-α) * ‖V x t‖ ^ 2
        ≤ Real.exp (-α * t) * ‖V x t‖ ^ 2 := mul_le_mul_of_nonneg_right hexp (sq_nonneg _)
      _ ≤ Real.exp (-α * t) * (ψ x * ‖V x t‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg _) hψ1) (Real.exp_pos _).le
      _ = Real.exp (-α * t) * ψ x * ‖V x t‖ ^ 2 := by ring
      _ ≤ M_ψ * neumannHeatSemigroup S g₀ t x := hcmp
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos α).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h2
  exact h2.trans_eq (by ring)

/-- Exact `eLpNorm` squaring identity: for `2 ≤ p < ∞` and `p' = p / 2`,
`eLpNorm (fun x ↦ ‖f x‖ ^ 2) p' μ = (eLpNorm f p μ) ^ 2`. -/
private lemma eLpNorm_norm_sq_half_exp {E : Type*} [NormedAddCommGroup E]
    {μ : Measure (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hpt : p < ⊤)
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun x ↦ ‖f x‖ ^ 2) (ENNReal.ofReal (p.toReal / 2)) μ = (eLpNorm f p μ) ^ 2 := by
  have hp_ne_top : p ≠ ⊤ := hpt.ne
  have hp_real : (2 : ℝ) ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_ne_top hp2
  have hp_pos : 0 < p.toReal := by linarith
  have hp_ne0 : p ≠ 0 := (lt_of_lt_of_le (by norm_num) hp2).ne'
  let p' : ℝ≥0∞ := ENNReal.ofReal (p.toReal / 2)
  have hp'_real : p'.toReal = p.toReal / 2 := ENNReal.toReal_ofReal (by linarith)
  have hp'_ne0 : p' ≠ 0 := by
    dsimp only [p']; rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
  have hp'_ne_top : p' ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsq_meas : AEStronglyMeasurable (fun x ↦ ‖f x‖ ^ 2) μ := hf.norm.pow 2
  rw [eLpNorm_eq_eLpNorm' hp'_ne0 hp'_ne_top hsq_meas,
    eLpNorm_eq_eLpNorm' hp_ne0 hp_ne_top hf,
    eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, hp'_real]
  have hfun : (fun x ↦ ‖‖f x‖ ^ 2‖ₑ ^ (p.toReal / 2)) = fun x ↦ ‖f x‖ₑ ^ p.toReal := by
    funext x
    rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    congr 1; norm_num; ring
  rw [hfun]
  congr 1; push_cast; field_simp

private lemma norm_Lp_sq_le_of_pointwise_neumannHeatOp
    (S : NeumannEigenbasis hn Ω hΩ ρ)
    (q p : ℝ≥0∞) (hq2 : 2 ≤ q) (hqp : q ≤ p) (hpt : p < ⊤)
    {t C_B : ℝ} (ht : 0 < t) (hCB : 0 ≤ C_B)
    {f : Lp (EuclideanSpace ℝ (Fin n)) p
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    {V₀ : Lp (EuclideanSpace ℝ (Fin n)) q
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    {g₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hg₀ : (g₀ : _ → ℝ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      fun y ↦ ‖V₀ y‖ ^ 2)
    (hpt_le : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
      ‖f x‖ ^ 2 ≤ C_B * neumannHeatSemigroup S g₀ t x)
    (q' p' : ℝ≥0∞) [Fact (1 ≤ q')] [Fact (1 ≤ p')]
    (hp' : p' = ENNReal.ofReal (p.toReal / 2))
    (g₀_q' : Lp ℝ q' (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hg₀_q' : (g₀_q' : _ → ℝ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      fun y ↦ ‖V₀ y‖ ^ 2) :
    ‖f‖ ^ 2 ≤ C_B * ‖neumannHeatOp S q' p' t g₀_q'‖ := by
  let SΩ : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set _)
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict SΩ
  have hp2 : 2 ≤ p := hq2.trans hqp
  have hsem_ae : (neumannHeatOp S q' p' t g₀_q' : _ → ℝ)
      =ᵐ[μ] neumannHeatSemigroup S g₀ t :=
    neumannHeatOp_ae_eq_semigroup S q' p' ht (hg₀_q'.trans hg₀.symm)
  have heLp : eLpNorm (fun x ↦ ‖f x‖ ^ 2) p' μ ≤
      ENNReal.ofReal C_B * eLpNorm (neumannHeatOp S q' p' t g₀_q') p' μ := by
    have hsm : eLpNorm (fun x ↦ C_B * (neumannHeatOp S q' p' t g₀_q') x) p' μ =
        ENNReal.ofReal C_B * eLpNorm (neumannHeatOp S q' p' t g₀_q') p' μ := by
      have hcs := eLpNorm_const_smul C_B (neumannHeatOp S q' p' t g₀_q' : _ → ℝ) p' μ
      have hfun : (C_B • (neumannHeatOp S q' p' t g₀_q' : _ → ℝ)) =
          fun x ↦ C_B * (neumannHeatOp S q' p' t g₀_q') x := rfl
      rw [hfun, Real.eNorm_eq_ofReal hCB] at hcs
      exact hcs
    rw [← hsm]
    refine eLpNorm_mono_ae ((Lp.aestronglyMeasurable f).norm.pow 2) ?_
    filter_upwards [hpt_le, hsem_ae] with x hle hse
    rw [Real.norm_of_nonneg (sq_nonneg _), hse]
    exact hle.trans (le_abs_self _)
  have hsq : eLpNorm (fun x ↦ ‖f x‖ ^ 2) p' μ =
      (eLpNorm (f : _ → EuclideanSpace ℝ (Fin n)) p μ) ^ 2 :=
    hp' ▸ eLpNorm_norm_sq_half_exp hp2 hpt (Lp.aestronglyMeasurable f)
  rw [hsq] at heLp
  have htr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) heLp
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal hCB, ← Lp.norm_def,
    ← Lp.norm_def] at htr
  exact htr

/-- **Short-time `L^q → L^p` Hodge heat bound on finite Hodge sums** (`2 ≤ q ≤ p < ∞`,
`0 < t ≤ 1`). -/
theorem exists_norm_hodgeHeatOp_finiteSum_shortTime
    (S : NeumannEigenbasis hn Ω hΩ ρ) (H : HodgeEigenbasis hn Ω hΩ.isSmoothBoundedDomain ρ)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_neg : ∀ x ∈ (closure (Ω : Set _))ᶜ, ρ x < 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1) :
    ∃ C_s : ℝ, 0 < C_s ∧
      ∀ (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)], 2 ≤ q → q ≤ p → p < ⊤ →
        ∀ {t : ℝ}, 0 < t → t ≤ 1 →
          ∀ (F : Finset H.idx) (c : H.idx → ℝ)
            (V₀ : Lp (EuclideanSpace ℝ (Fin n)) q
              (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))),
            ((V₀ : _ → EuclideanSpace ℝ (Fin n))
              =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
                fun x ↦ ∑ j ∈ F, c j • H.eigfun j x) →
            ‖hodgeHeatOp H q p t V₀‖ ≤
              C_s * t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹)) * ‖V₀‖ := by
  let SΩ : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set _)
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict SΩ
  obtain ⟨C_B, hCB_pos, hBoch⟩ :=
    exists_hodgeFiniteSum_bochner_pointwise S H hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm
  obtain ⟨C_N, hCN_pos, hNeum⟩ :=
    exists_norm_neumannHeatOp_general_bound S hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm
  let C_s : ℝ := Real.sqrt (C_B * (2 * C_N))
  refine ⟨C_s, Real.sqrt_pos.mpr (by positivity),
    fun q p _ _ hq2 hqp hpt {t} ht ht1 F c V₀ hV₀ ↦ ?_⟩
  have hqt : q < ⊤ := lt_of_le_of_lt hqp hpt
  have hq_real : (2 : ℝ) ≤ q.toReal := by simpa using ENNReal.toReal_mono hqt.ne hq2
  have hp_real : (2 : ℝ) ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt.ne (hq2.trans hqp)
  let q' : ℝ≥0∞ := ENNReal.ofReal (q.toReal / 2)
  let p' : ℝ≥0∞ := ENNReal.ofReal (p.toReal / 2)
  have hq'_ge1 : 1 ≤ q' := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hp'_ge1 : 1 ≤ p' := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hqp' : q' ≤ p' :=
    ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (ENNReal.toReal_mono hpt.ne hqp)
      (by norm_num))
  have hg₀_mem2 : MemLp (fun y ↦ ‖V₀ y‖ ^ 2) 2 μ := by
    have hf₀_cont : Continuous (fun y ↦ ‖∑ j ∈ F, c j • H.eigfun j y‖ ^ 2) :=
      (continuous_sum_finset F (fun j y ↦ c j • H.eigfun j y) fun j _ ↦
        (continuous_const_smul (c j)).comp (H.eigfun_contDiff j).continuous).norm.pow 2
    obtain ⟨B, hB⟩ :=
      hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn hf₀_cont.continuousOn
    have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
    have hmem_s : MemLp (fun y ↦ ‖∑ j ∈ F, c j • H.eigfun j y‖ ^ 2) 2 μ :=
      MemLp.of_bound ((hf₀_cont.continuousOn.mono subset_closure).aestronglyMeasurable
        Ω.isOpen.measurableSet) B
        ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun y hy ↦ hB y (subset_closure hy))
    exact hmem_s.ae_eq (hV₀.symm.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy])
  have hg₀_memq' : MemLp (fun y ↦ ‖V₀ y‖ ^ 2) q' μ := by
    rw [memLp_iff, show q' = ENNReal.ofReal (q.toReal / 2) from rfl,
      eLpNorm_norm_sq_half_exp hq2 hqt (Lp.aestronglyMeasurable V₀)]
    exact ENNReal.pow_lt_top (Lp.eLpNorm_lt_top V₀)
  let g₀ : Lp ℝ 2 μ := hg₀_mem2.toLp _
  let g₀_q' : Lp ℝ q' μ := hg₀_memq'.toLp _
  have hg₀_ae : (g₀ : _ → ℝ) =ᵐ[μ] fun y ↦ ‖V₀ y‖ ^ 2 := hg₀_mem2.coeFn_toLp
  have hg₀_q'_ae : (g₀_q' : _ → ℝ) =ᵐ[μ] fun y ↦ ‖V₀ y‖ ^ 2 := hg₀_memq'.coeFn_toLp
  have hnorm_g₀q' : ‖g₀_q'‖ = ‖V₀‖ ^ 2 := by
    rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_pow]
    congr 1
    rw [eLpNorm_congr_ae hg₀_q'_ae]
    exact eLpNorm_norm_sq_half_exp hq2 hqt (Lp.aestronglyMeasurable V₀)
  have hpt_le : ∀ᵐ x ∂μ, ‖(hodgeHeatOp H q p t V₀) x‖ ^ 2 ≤
      C_B * neumannHeatSemigroup S g₀ t x := by
    have hg₀_sum : (g₀ : _ → ℝ) =ᵐ[μ] fun y ↦ ‖∑ j ∈ F, c j • H.eigfun j y‖ ^ 2 :=
      hg₀_ae.trans (hV₀.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy])
    filter_upwards [hodgeHeatOp_finiteSum_ae H q p ht F c hV₀,
      ae_restrict_mem Ω.isOpen.measurableSet] with x hx_eq hxΩ
    rw [hx_eq]
    exact hBoch F c g₀ hg₀_sum ht ht1 x (subset_closure hxΩ)
  have hsq_le : ‖hodgeHeatOp H q p t V₀‖ ^ 2 ≤
      C_B * ‖@neumannHeatOp n hn Ω hΩ ρ S q' p' ⟨hq'_ge1⟩ ⟨hp'_ge1⟩ t g₀_q'‖ :=
    @norm_Lp_sq_le_of_pointwise_neumannHeatOp n hn Ω hΩ ρ S q p hq2 hqp hpt t C_B ht
      hCB_pos.le (hodgeHeatOp H q p t V₀) V₀ g₀ hg₀_ae hpt_le q' p' ⟨hq'_ge1⟩ ⟨hp'_ge1⟩ rfl
      g₀_q' hg₀_q'_ae
  have hN := @hNeum q' p' ⟨hq'_ge1⟩ ⟨hp'_ge1⟩ hqp' t ht g₀_q'
  have hexp_eq : -(n : ℝ) / 2 * (q'.toReal⁻¹ - p'.toReal⁻¹) =
      2 * (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹)) := by
    have hq'r : q'.toReal = q.toReal / 2 := ENNReal.toReal_ofReal (by linarith)
    have hp'r : p'.toReal = p.toReal / 2 := ENNReal.toReal_ofReal (by linarith)
    rw [hq'r, hp'r]; field_simp
  have hθ_nn : 0 ≤ q.toReal⁻¹ - p.toReal⁻¹ :=
    sub_nonneg.mpr (inv_anti₀ (by linarith) (ENNReal.toReal_mono hpt.ne hqp))
  have hpow_ge1 : (1 : ℝ) ≤ t ^ (-(n : ℝ) / 2 * (q'.toReal⁻¹ - p'.toReal⁻¹)) := by
    rw [hexp_eq]
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hneg : 2 * (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹)) ≤ 0 := by nlinarith
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht1 hneg
  have hpow_sq : t ^ (-(n : ℝ) / 2 * (q'.toReal⁻¹ - p'.toReal⁻¹)) =
      (t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) ^ 2 := by
    rw [hexp_eq, mul_comm, Real.rpow_mul ht.le, Real.rpow_two]
  have hnorm_g₀q'_nn : 0 ≤ ‖g₀_q'‖ := by rw [Lp.norm_def]; exact ENNReal.toReal_nonneg
  have hsq_final : ‖hodgeHeatOp H q p t V₀‖ ^ 2 ≤
      (C_s * t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹)) * ‖V₀‖) ^ 2 := by
    calc ‖hodgeHeatOp H q p t V₀‖ ^ 2
        ≤ C_B * (C_N * (1 + t ^ (-(n : ℝ) / 2 * (q'.toReal⁻¹ - p'.toReal⁻¹))) * ‖g₀_q'‖) :=
          hsq_le.trans (mul_le_mul_of_nonneg_left hN hCB_pos.le)
      _ ≤ C_B * (C_N * (2 * t ^ (-(n : ℝ) / 2 * (q'.toReal⁻¹ - p'.toReal⁻¹))) * ‖g₀_q'‖) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by linarith) hCN_pos.le) hnorm_g₀q'_nn) hCB_pos.le
      _ = (C_B * (2 * C_N)) * (t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) ^ 2 *
            ‖V₀‖ ^ 2 := by
          rw [hpow_sq, hnorm_g₀q']; ring
      _ = (C_s * t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹)) * ‖V₀‖) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith [norm_nonneg (hodgeHeatOp H q p t V₀),
    show 0 ≤ C_s * t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹)) * ‖V₀‖ by
      have : 0 ≤ C_s := Real.sqrt_nonneg _
      have : 0 ≤ t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹)) := Real.rpow_nonneg ht.le _
      positivity]

/-- **`p`-independent short-time `L^p → L^p` Hodge heat bound on finite Hodge sums**
(`2 ≤ p < ∞`, `0 < t ≤ 1`). -/
theorem exists_norm_hodgeHeatOp_finiteSum_self_shortTime
    (S : NeumannEigenbasis hn Ω hΩ ρ) (H : HodgeEigenbasis hn Ω hΩ.isSmoothBoundedDomain ρ)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_neg : ∀ x ∈ (closure (Ω : Set _))ᶜ, ρ x < 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1) :
    ∃ C_0 : ℝ, 0 < C_0 ∧
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 2 ≤ p → p < ⊤ →
        ∀ {t : ℝ}, 0 < t → t ≤ 1 →
          ∀ (F : Finset H.idx) (c : H.idx → ℝ)
            (V₀ : Lp (EuclideanSpace ℝ (Fin n)) p
              (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))),
            ((V₀ : _ → EuclideanSpace ℝ (Fin n))
              =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
                fun x ↦ ∑ j ∈ F, c j • H.eigfun j x) →
            ‖hodgeHeatOp H p p t V₀‖ ≤ C_0 * ‖V₀‖ := by
  let SΩ : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set _)
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict SΩ
  obtain ⟨C_B, hCB_pos, hBoch⟩ :=
    exists_hodgeFiniteSum_bochner_pointwise S H hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm
  let C_0 : ℝ := Real.sqrt C_B
  refine ⟨C_0, Real.sqrt_pos.mpr hCB_pos, fun p _ hp2 hpt {t} ht ht1 F c V₀ hV₀ ↦ ?_⟩
  have hp_real : (2 : ℝ) ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt.ne hp2
  let p' : ℝ≥0∞ := ENNReal.ofReal (p.toReal / 2)
  have hp'_ge1 : 1 ≤ p' := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hg₀_mem2 : MemLp (fun y ↦ ‖V₀ y‖ ^ 2) 2 μ := by
    have hf₀_cont : Continuous (fun y ↦ ‖∑ j ∈ F, c j • H.eigfun j y‖ ^ 2) :=
      (continuous_sum_finset F (fun j y ↦ c j • H.eigfun j y) fun j _ ↦
        (continuous_const_smul (c j)).comp (H.eigfun_contDiff j).continuous).norm.pow 2
    obtain ⟨B, hB⟩ :=
      hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn hf₀_cont.continuousOn
    have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
    have hmem_s : MemLp (fun y ↦ ‖∑ j ∈ F, c j • H.eigfun j y‖ ^ 2) 2 μ :=
      MemLp.of_bound ((hf₀_cont.continuousOn.mono subset_closure).aestronglyMeasurable
        Ω.isOpen.measurableSet) B
        ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun y hy ↦ hB y (subset_closure hy))
    exact hmem_s.ae_eq (hV₀.symm.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy])
  have hg₀_memp' : MemLp (fun y ↦ ‖V₀ y‖ ^ 2) p' μ := by
    rw [memLp_iff, show p' = ENNReal.ofReal (p.toReal / 2) from rfl,
      eLpNorm_norm_sq_half_exp hp2 hpt (Lp.aestronglyMeasurable V₀)]
    exact ENNReal.pow_lt_top (Lp.eLpNorm_lt_top V₀)
  let g₀ : Lp ℝ 2 μ := hg₀_mem2.toLp _
  let g₀_p' : Lp ℝ p' μ := hg₀_memp'.toLp _
  have hg₀_ae : (g₀ : _ → ℝ) =ᵐ[μ] fun y ↦ ‖V₀ y‖ ^ 2 := hg₀_mem2.coeFn_toLp
  have hg₀_p'_ae : (g₀_p' : _ → ℝ) =ᵐ[μ] fun y ↦ ‖V₀ y‖ ^ 2 := hg₀_memp'.coeFn_toLp
  have hnorm_g₀p' : ‖g₀_p'‖ = ‖V₀‖ ^ 2 := by
    rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_pow]
    congr 1
    rw [eLpNorm_congr_ae hg₀_p'_ae]
    exact eLpNorm_norm_sq_half_exp hp2 hpt (Lp.aestronglyMeasurable V₀)
  have hpt_le : ∀ᵐ x ∂μ, ‖(hodgeHeatOp H p p t V₀) x‖ ^ 2 ≤
      C_B * neumannHeatSemigroup S g₀ t x := by
    have hg₀_sum : (g₀ : _ → ℝ) =ᵐ[μ] fun y ↦ ‖∑ j ∈ F, c j • H.eigfun j y‖ ^ 2 :=
      hg₀_ae.trans (hV₀.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy])
    filter_upwards [hodgeHeatOp_finiteSum_ae H p p ht F c hV₀,
      ae_restrict_mem Ω.isOpen.measurableSet] with x hx_eq hxΩ
    rw [hx_eq]
    exact hBoch F c g₀ hg₀_sum ht ht1 x (subset_closure hxΩ)
  have hsq_le : ‖hodgeHeatOp H p p t V₀‖ ^ 2 ≤
      C_B * ‖@neumannHeatOp n hn Ω hΩ ρ S p' p' ⟨hp'_ge1⟩ ⟨hp'_ge1⟩ t g₀_p'‖ :=
    @norm_Lp_sq_le_of_pointwise_neumannHeatOp n hn Ω hΩ ρ S p p hp2 le_rfl hpt t C_B ht
      hCB_pos.le (hodgeHeatOp H p p t V₀) V₀ g₀ hg₀_ae hpt_le p' p' ⟨hp'_ge1⟩ ⟨hp'_ge1⟩ rfl
      g₀_p' hg₀_p'_ae
  have hN := @norm_neumannHeatOp_self_le n hn Ω hΩ ρ S hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm
    p' ⟨hp'_ge1⟩ t ht.le g₀_p'
  have hsq_final : ‖hodgeHeatOp H p p t V₀‖ ^ 2 ≤ (C_0 * ‖V₀‖) ^ 2 := by
    calc ‖hodgeHeatOp H p p t V₀‖ ^ 2
        ≤ C_B * ‖g₀_p'‖ := hsq_le.trans (mul_le_mul_of_nonneg_left hN hCB_pos.le)
      _ = (C_0 * ‖V₀‖) ^ 2 := by
          rw [hnorm_g₀p', mul_pow, Real.sq_sqrt hCB_pos.le]
  nlinarith [norm_nonneg (hodgeHeatOp H p p t V₀),
    mul_nonneg (Real.sqrt_nonneg C_B) (norm_nonneg V₀)]

end BochnerShortTime

end

end

end TauCeti.PDE
