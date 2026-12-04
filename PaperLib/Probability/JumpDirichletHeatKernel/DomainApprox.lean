module

public import PaperLib.Probability.JumpDirichletHeatKernel.DomainGeometry
public import PaperLib.Probability.JumpDirichletHeatKernel.JumpEnergyApprox

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Local Inward Translation Geometry and `C_c^{Lip}(D)` Density in `ℱ₀(D)`

Establishes compactly supported Lipschitz density in `ℱ₀(D)` for every open set `D ⊆ ℝᵈ`
satisfying the local inward translation property `HasLocalInwardTranslation D`:

1. `HasLocalInwardTranslation` and verification for `Set.univ`, open balls, every
   `IsC1HolderOpenSet`, and every `C^{1,η}` collar cylinder `c1HolderCylinder`.
2. Finite Lipschitz partition of unity, inward translation, and smooth mollification yielding
   `C_c^{Lip}(D)` density in `L²(ℝᵈ) ∩ ℱ(ℝᵈ)` functions vanishing outside `D` (preserving
   nonnegativity).
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped Convolution ENNReal NNReal InnerProductSpace Pointwise

namespace ProbabilityTheory

/-! ### 1. Local Inward Translation Property and Geometric Classes -/

section LocalInwardTranslation

variable {d : ℕ}

/-- An open set `D ⊆ ℝᵈ` satisfies the local inward translation property if near every boundary
point `Q ∈ ∂D` there exist a radius `r > 0` and a direction `v ∈ ℝᵈ` such that translating any
point of `closure (D ∩ B(Q, r))` by `t • v` (`0 < t < r`) maps it strictly into `D`. -/
def HasLocalInwardTranslation (D : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsOpen D ∧ ∀ Q ∈ frontier D, ∃ (r : ℝ) (v : EuclideanSpace ℝ (Fin d)),
    0 < r ∧ ∀ x ∈ closure (D ∩ Metric.ball Q r), ∀ t ∈ Ioo (0 : ℝ) r, x + t • v ∈ D

/-- Definitional characterization of `HasLocalInwardTranslation`. -/
@[simp, grind =]
lemma hasLocalInwardTranslation_iff (D : Set (EuclideanSpace ℝ (Fin d))) :
    HasLocalInwardTranslation D ↔
      IsOpen D ∧ ∀ Q ∈ frontier D, ∃ (r : ℝ) (v : EuclideanSpace ℝ (Fin d)),
        0 < r ∧ ∀ x ∈ closure (D ∩ Metric.ball Q r), ∀ t ∈ Ioo (0 : ℝ) r, x + t • v ∈ D :=
  Iff.rfl

/-- Every set satisfying `HasLocalInwardTranslation` is open. -/
lemma HasLocalInwardTranslation.isOpen {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : HasLocalInwardTranslation D) : IsOpen D := hD.1

/-- `Set.univ` trivially satisfies `HasLocalInwardTranslation`. -/
theorem hasLocalInwardTranslation_univ :
    HasLocalInwardTranslation (Set.univ : Set (EuclideanSpace ℝ (Fin d))) := by
  refine ⟨isOpen_univ, fun Q hQ ↦ ?_⟩
  simp [frontier_univ] at hQ

/-- Every open ball `Metric.ball x₀ R` (`0 < R`) satisfies `HasLocalInwardTranslation`. -/
theorem hasLocalInwardTranslation_ball (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    HasLocalInwardTranslation (Metric.ball x₀ R) := by
  refine ⟨Metric.isOpen_ball, fun Q hQ ↦ ?_⟩
  have hQ_norm : ‖Q - x₀‖ = R := by
    have hcl : Q ∈ Metric.closedBall x₀ R :=
      closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall hQ.1
    have hnot : Q ∉ Metric.ball x₀ R := by
      simpa [Metric.isOpen_ball.interior_eq] using hQ.2
    rw [Metric.mem_closedBall, dist_eq_norm] at hcl
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnot
    exact le_antisymm hcl hnot
  refine ⟨R / 4, R⁻¹ • (x₀ - Q), by positivity, fun x hx t ht ↦ ?_⟩
  have hx_cl : x ∈ Metric.closedBall x₀ R :=
    closure_minimal (inter_subset_left.trans Metric.ball_subset_closedBall)
      Metric.isClosed_closedBall hx
  have hx_Q : x ∈ Metric.closedBall Q (R / 4) :=
    closure_minimal (inter_subset_right.trans Metric.ball_subset_closedBall)
      Metric.isClosed_closedBall hx
  rw [Metric.mem_closedBall, dist_eq_norm] at hx_cl hx_Q
  have hv_norm : ‖R⁻¹ • (x₀ - Q)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), norm_sub_rev, hQ_norm,
      inv_mul_cancel₀ hR.ne']
  have hinner : ⟪x - x₀, R⁻¹ • (x₀ - Q)⟫_ℝ ≤ -(3 / 4) * R := by
    rw [real_inner_smul_right]
    have hsplit : ⟪x - x₀, x₀ - Q⟫_ℝ = ⟪x - Q, x₀ - Q⟫_ℝ - ‖Q - x₀‖ ^ 2 := by
      have h1 : x - x₀ = (x - Q) - (x₀ - Q) := by abel
      rw [h1, inner_sub_left, real_inner_self_eq_norm_sq, norm_sub_rev]
    have hcs : ⟪x - Q, x₀ - Q⟫_ℝ ≤ ‖x - Q‖ * ‖x₀ - Q‖ := real_inner_le_norm _ _
    rw [norm_sub_rev x₀ Q, hQ_norm] at hcs
    have hle1 : ⟪x - x₀, x₀ - Q⟫_ℝ ≤ -(3 / 4) * R ^ 2 := by
      rw [hsplit, hQ_norm]
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr hR.le)
    calc R⁻¹ * ⟪x - x₀, x₀ - Q⟫_ℝ
        ≤ R⁻¹ * (-(3 / 4) * R ^ 2) := hmul
      _ = -(3 / 4) * R := by field_simp [hR.ne']
  rw [Metric.mem_ball, dist_eq_norm]
  have hsq : ‖x + t • (R⁻¹ • (x₀ - Q)) - x₀‖ ^ 2 < R ^ 2 := by
    have hrew : x + t • (R⁻¹ • (x₀ - Q)) - x₀ = (x - x₀) + t • (R⁻¹ • (x₀ - Q)) := by abel
    rw [hrew, norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht.1.le, hv_norm, mul_one,
      real_inner_smul_right]
    have hx_sq : ‖x - x₀‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx_cl 2
    nlinarith [ht.1, ht.2]
  nlinarith [norm_nonneg (x + t • (R⁻¹ • (x₀ - Q)) - x₀)]

/-- Every uniform `C^{1,η}` open set satisfies `HasLocalInwardTranslation`. -/
theorem IsC1HolderOpenSet.hasLocalInwardTranslation {η r₀ Λ₀ : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsC1HolderOpenSet η r₀ Λ₀ D) :
    HasLocalInwardTranslation D := by
  refine ⟨hD.isOpen, fun Q hQ ↦ ?_⟩
  obtain ⟨n, φ, hn, _, hdiff, _, hinv, _, _, hchart⟩ := hD.2.2.2.2.2 Q hQ
  have hr₀ : 0 < r₀ := hD.r0_pos
  refine ⟨r₀ / 3, n, by positivity, fun x hx t ht ↦ ?_⟩
  have hx_cb : x ∈ Metric.closedBall Q (r₀ / 3) :=
    closure_minimal (inter_subset_right.trans Metric.ball_subset_closedBall)
      Metric.isClosed_closedBall hx
  have hx_dist : ‖x - Q‖ ≤ r₀ / 3 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx_cb
  have hxt_ball : x + t • n ∈ Metric.ball Q r₀ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hrew : x + t • n - Q = (x - Q) + t • n := by abel
    rw [hrew]
    calc ‖(x - Q) + t • n‖
        ≤ ‖x - Q‖ + ‖t • n‖ := norm_add_le _ _
      _ = ‖x - Q‖ + t := by rw [norm_smul, Real.norm_of_nonneg ht.1.le, hn, mul_one]
      _ < r₀ := by linarith [ht.2]
  have hle_x : φ (x - Q) ≤ ⟪x - Q, n⟫_ℝ := by
    have hclosed : IsClosed {z : EuclideanSpace ℝ (Fin d) | φ (z - Q) ≤ ⟪z - Q, n⟫_ℝ} :=
      isClosed_le (hdiff.continuous.comp (continuous_id.sub continuous_const))
        ((continuous_id.sub continuous_const).inner continuous_const)
    have hsub : D ∩ Metric.ball Q (r₀ / 3) ⊆
        {z : EuclideanSpace ℝ (Fin d) | φ (z - Q) ≤ ⟪z - Q, n⟫_ℝ} := fun z hz ↦
      ((hchart z (Metric.ball_subset_ball (by linarith) hz.2)).mp hz.1).le
    exact closure_minimal hsub hclosed hx
  rw [hchart (x + t • n) hxt_ball]
  have hrew : x + t • n - Q = (x - Q) + t • n := by abel
  rw [hrew, hinv (x - Q) t, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    hn, one_pow, mul_one]
  linarith [ht.1]

/-- Local `C^{1,η}` collar cylinder in shear coordinates around `Q` with unit normal `n`,
graph function `φ`, horizontal radius `ρ`, and vertical height `h`. -/
def c1HolderCylinder (Q n : EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (ρ h : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ‖(x - Q) - ⟪x - Q, n⟫_ℝ • n‖ < ρ ∧
    φ (x - Q) < ⟪x - Q, n⟫_ℝ ∧ ⟪x - Q, n⟫_ℝ < φ (x - Q) + h}

/-- Membership characterization for `c1HolderCylinder`. -/
@[simp, grind =]
lemma mem_c1HolderCylinder_iff (Q n : EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (ρ h : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ c1HolderCylinder Q n φ ρ h ↔
      ‖(x - Q) - ⟪x - Q, n⟫_ℝ • n‖ < ρ ∧
      φ (x - Q) < ⟪x - Q, n⟫_ℝ ∧ ⟪x - Q, n⟫_ℝ < φ (x - Q) + h :=
  Iff.rfl

/-- `c1HolderCylinder` is open whenever `φ` is continuous. -/
lemma isOpen_c1HolderCylinder {Q n : EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Continuous φ) (ρ h : ℝ) :
    IsOpen (c1HolderCylinder Q n φ ρ h) := by
  have hsub : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ x - Q) :=
    continuous_id.sub continuous_const
  have hdot : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x - Q, n⟫_ℝ) :=
    hsub.inner continuous_const
  have hproj : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖(x - Q) - ⟪x - Q, n⟫_ℝ • n‖) :=
    (hsub.sub (hdot.smul continuous_const)).norm
  have hφc : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ φ (x - Q)) := hφ.comp hsub
  exact (isOpen_lt hproj continuous_const).inter
    ((isOpen_lt hφc hdot).inter (isOpen_lt hdot (hφc.add continuous_const)))

/-- Every `C^{1,η}` collar cylinder `c1HolderCylinder Q n φ ρ h` with `‖n‖ = 1`, `φ 0 = 0`,
`n`-invariant `φ`, and `‖fderiv φ‖ ≤ Λ₀` is bounded and contained in
`Metric.ball Q ((1 + Λ₀) * ρ + h)`. -/
lemma c1HolderCylinder_subset_ball {Q n : EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {Λ₀ ρ h : ℝ}
    (hn : ‖n‖ = 1) (hφ0 : φ 0 = 0) (hdiff : Differentiable ℝ φ)
    (hinv : ∀ v (t : ℝ), φ (v + t • n) = φ v)
    (hbd : ∀ u, ‖fderiv ℝ φ u‖ ≤ Λ₀) (hΛ₀ : 0 ≤ Λ₀) :
    c1HolderCylinder Q n φ ρ h ⊆ Metric.ball Q ((1 + Λ₀) * ρ + h) := by
  have hlip : LipschitzWith Λ₀.toNNReal φ :=
    lipschitzWith_of_nnNorm_fderiv_le hdiff fun u ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hΛ₀]
      exact hbd u
  intro x hx
  rcases hx with ⟨hhor, hlo, hhi⟩
  set y' : EuclideanSpace ℝ (Fin d) := (x - Q) - ⟪x - Q, n⟫_ℝ • n
  have hφ_eq : φ (x - Q) = φ y' := by
    have h1 : x - Q = y' + ⟪x - Q, n⟫_ℝ • n := by dsimp only [y']; abel
    rw [h1, hinv]
  have hφ_abs : |φ y'| ≤ Λ₀ * ‖y'‖ := by
    have hd := hlip.dist_le_mul y' 0
    rw [Real.dist_eq, hφ0, sub_zero, dist_zero_right, Real.coe_toNNReal _ hΛ₀] at hd
    exact hd
  have hdot_abs : |⟪x - Q, n⟫_ℝ| < Λ₀ * ρ + h := by
    rw [hφ_eq] at hlo hhi
    rw [abs_lt]
    have h1 : |φ y'| ≤ Λ₀ * ρ := hφ_abs.trans (mul_le_mul_of_nonneg_left hhor.le hΛ₀)
    exact ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hdec : x - Q = y' + ⟪x - Q, n⟫_ℝ • n := by dsimp only [y']; abel
  rw [hdec]
  calc ‖y' + ⟪x - Q, n⟫_ℝ • n‖
      ≤ ‖y'‖ + ‖⟪x - Q, n⟫_ℝ • n‖ := norm_add_le _ _
    _ = ‖y'‖ + |⟪x - Q, n⟫_ℝ| := by rw [norm_smul, Real.norm_eq_abs, hn, mul_one]
    _ < (1 + Λ₀) * ρ + h := by linarith

private lemma c1HolderCylinder_inward_of_norm_lt {Q n P : EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ h : ℝ}
    (hn : ‖n‖ = 1) (hφc : Continuous φ) (hinv : ∀ v (t : ℝ), φ (v + t • n) = φ v)
    (hh : 0 < h)
    (hP_hor : ‖(P - Q) - ⟪P - Q, n⟫_ℝ • n‖ < ρ)
    (hP_vert : ⟪P - Q, n⟫_ℝ - φ (P - Q) = 0 ∨ ⟪P - Q, n⟫_ℝ - φ (P - Q) = h) :
    ∃ (r : ℝ) (v : EuclideanSpace ℝ (Fin d)), 0 < r ∧
      ∀ x ∈ closure (c1HolderCylinder Q n φ ρ h ∩ Metric.ball P r),
        ∀ t ∈ Ioo (0 : ℝ) r, x + t • v ∈ c1HolderCylinder Q n φ ρ h := by
  let C := c1HolderCylinder Q n φ ρ h
  let y' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ (x - Q) - ⟪x - Q, n⟫_ℝ • n
  let s : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ⟪x - Q, n⟫_ℝ - φ (x - Q)
  have hsub : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ x - Q) :=
    continuous_id.sub continuous_const
  have hdot : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x - Q, n⟫_ℝ) :=
    hsub.inner continuous_const
  have hy'_cont : Continuous y' := hsub.sub (hdot.smul continuous_const)
  have hs_cont : Continuous s := hdot.sub (hφc.comp hsub)
  have hcl_C : ∀ x ∈ closure C, 0 ≤ s x ∧ s x ≤ h := fun x hx ↦
    ⟨closure_minimal (fun z (hz : z ∈ c1HolderCylinder Q n φ ρ h) ↦ sub_nonneg.mpr hz.2.1.le)
        (isClosed_le continuous_const hs_cont) hx,
     closure_minimal (fun z (hz : z ∈ c1HolderCylinder Q n φ ρ h) ↦
        sub_le_iff_le_add'.mpr hz.2.2.le)
        (isClosed_le hs_cont continuous_const) hx⟩
  have hy'_shift : ∀ x (t : ℝ), y' (x + t • n) = y' x := fun x t ↦ by
    dsimp only [y']
    have h1 : x + t • n - Q = (x - Q) + t • n := by abel
    rw [h1, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow,
      mul_one, add_smul]
    abel
  have hs_shift : ∀ x (t : ℝ), s (x + t • n) = s x + t := fun x t ↦ by
    dsimp only [s]
    have h1 : x + t • n - Q = (x - Q) + t • n := by abel
    rw [h1, hinv, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow,
      mul_one]
    ring
  rcases hP_vert with hP0 | hPh
  · have hopen : IsOpen {x : EuclideanSpace ℝ (Fin d) | ‖y' x‖ < ρ ∧ s x < h / 2} :=
      (isOpen_lt hy'_cont.norm continuous_const).inter (isOpen_lt hs_cont continuous_const)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hopen P ⟨hP_hor, by linarith⟩
    refine ⟨min (δ / 2) (h / 4), n, by positivity, fun x hx t ht ↦ ?_⟩
    have hx_C : x ∈ closure C := closure_mono inter_subset_left hx
    have hx_cb : x ∈ Metric.closedBall P (min (δ / 2) (h / 4)) :=
      closure_minimal (inter_subset_right.trans Metric.ball_subset_closedBall)
        Metric.isClosed_closedBall hx
    have hx_ball : x ∈ Metric.ball P δ :=
      Metric.closedBall_subset_ball (by linarith [min_le_left (δ / 2) (h / 4)]) hx_cb
    obtain ⟨hx_hor, hx_s⟩ := hδ hx_ball
    obtain ⟨hs0, _⟩ := hcl_C x hx_C
    have ht_h : t < h / 4 := ht.2.trans_le (min_le_right _ _)
    refine ⟨by change ‖y' (x + t • n)‖ < ρ; rw [hy'_shift]; exact hx_hor, ?_, ?_⟩
    · have := hs_shift x t; dsimp only [s] at this hs0; linarith [ht.1]
    · have := hs_shift x t; dsimp only [s] at this hx_s; linarith
  · have hopen : IsOpen {x : EuclideanSpace ℝ (Fin d) | ‖y' x‖ < ρ ∧ h / 2 < s x} :=
      (isOpen_lt hy'_cont.norm continuous_const).inter (isOpen_lt continuous_const hs_cont)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hopen P ⟨hP_hor, by linarith⟩
    refine ⟨min (δ / 2) (h / 4), -n, by positivity, fun x hx t ht ↦ ?_⟩
    have hx_C : x ∈ closure C := closure_mono inter_subset_left hx
    have hx_cb : x ∈ Metric.closedBall P (min (δ / 2) (h / 4)) :=
      closure_minimal (inter_subset_right.trans Metric.ball_subset_closedBall)
        Metric.isClosed_closedBall hx
    have hx_ball : x ∈ Metric.ball P δ :=
      Metric.closedBall_subset_ball (by linarith [min_le_left (δ / 2) (h / 4)]) hx_cb
    obtain ⟨hx_hor, hx_s⟩ := hδ hx_ball
    obtain ⟨_, hsh⟩ := hcl_C x hx_C
    have ht_h : t < h / 4 := ht.2.trans_le (min_le_right _ _)
    have hneg : x + t • (-n) = x + (-t) • n := by rw [smul_neg, neg_smul]
    rw [hneg]
    refine ⟨by change ‖y' (x + (-t) • n)‖ < ρ; rw [hy'_shift]; exact hx_hor, ?_, ?_⟩
    · have := hs_shift x (-t); dsimp only [s] at this hx_s; linarith
    · have := hs_shift x (-t); dsimp only [s] at this hsh; linarith [ht.1]

/-- Every `C^{1,η}` collar cylinder satisfies `HasLocalInwardTranslation`. -/
theorem hasLocalInwardTranslation_c1HolderCylinder {Q n : EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {Λ₀ ρ h : ℝ}
    (hn : ‖n‖ = 1) (hdiff : Differentiable ℝ φ)
    (hinv : ∀ v (t : ℝ), φ (v + t • n) = φ v)
    (hbd : ∀ u, ‖fderiv ℝ φ u‖ ≤ Λ₀) (hΛ₀ : 0 ≤ Λ₀) (hρ : 0 < ρ) (hh : 0 < h) :
    HasLocalInwardTranslation (c1HolderCylinder Q n φ ρ h) := by
  let C := c1HolderCylinder Q n φ ρ h
  let y' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ (x - Q) - ⟪x - Q, n⟫_ℝ • n
  let s : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ⟪x - Q, n⟫_ℝ - φ (x - Q)
  have hlip : LipschitzWith Λ₀.toNNReal φ :=
    lipschitzWith_of_nnNorm_fderiv_le hdiff fun u ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hΛ₀]
      exact hbd u
  have hsub : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ x - Q) :=
    continuous_id.sub continuous_const
  have hdot : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x - Q, n⟫_ℝ) :=
    hsub.inner continuous_const
  have hy'_cont : Continuous y' := hsub.sub (hdot.smul continuous_const)
  have hs_cont : Continuous s := hdot.sub (hdiff.continuous.comp hsub)
  have hcl_C : ∀ x ∈ closure C, ‖y' x‖ ≤ ρ ∧ 0 ≤ s x ∧ s x ≤ h := fun x hx ↦
    ⟨closure_minimal (fun z (hz : z ∈ c1HolderCylinder Q n φ ρ h) ↦ hz.1.le)
       (isClosed_le hy'_cont.norm continuous_const) hx,
     closure_minimal (fun z (hz : z ∈ c1HolderCylinder Q n φ ρ h) ↦ sub_nonneg.mpr hz.2.1.le)
       (isClosed_le continuous_const hs_cont) hx,
     closure_minimal (fun z (hz : z ∈ c1HolderCylinder Q n φ ρ h) ↦
        sub_le_iff_le_add'.mpr hz.2.2.le)
       (isClosed_le hs_cont continuous_const) hx⟩
  refine ⟨isOpen_c1HolderCylinder hdiff.continuous ρ h, fun P hP ↦ ?_⟩
  obtain ⟨hP_hor_le, hP_s0, hP_sh⟩ := hcl_C P hP.1
  have hP_not : P ∉ C := fun hmem ↦
    hP.2 (by rw [(isOpen_c1HolderCylinder hdiff.continuous ρ h).interior_eq]; exact hmem)
  by_cases hhor_lt : ‖y' P‖ < ρ
  · have hP_vert : s P = 0 ∨ s P = h := by
      by_contra hneither
      push Not at hneither
      have hs_pos : 0 < s P := lt_of_le_of_ne hP_s0 (Ne.symm hneither.1)
      have hs_lt : s P < h := lt_of_le_of_ne hP_sh hneither.2
      exact hP_not ⟨hhor_lt, by dsimp only [s] at hs_pos; linarith,
        by dsimp only [s] at hs_lt; linarith⟩
    exact c1HolderCylinder_inward_of_norm_lt hn hdiff.continuous hinv hh hhor_lt hP_vert
  · have hP_eq : ‖y' P‖ = ρ := le_antisymm hP_hor_le (not_lt.mp hhor_lt)
    let w : EuclideanSpace ℝ (Fin d) := -(ρ⁻¹ • y' P)
    have hw_norm : ‖w‖ = 1 := by
      dsimp only [w]
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), hP_eq,
        inv_mul_cancel₀ hρ.ne']
    have hw_orth : ⟪w, n⟫_ℝ = 0 := by
      dsimp only [w, y']
      rw [inner_neg_left, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hn, one_pow, mul_one, sub_self, mul_zero, neg_zero]
    have hPw : ⟪y' P, w⟫_ℝ = -ρ := by
      dsimp only [w]
      rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hP_eq]
      field_simp [hρ.ne']
    have hy'_move : ∀ (x : EuclideanSpace ℝ (Fin d)) (t c : ℝ),
        y' (x + t • (w + c • n)) = y' x + t • w := fun x t c ↦ by
      dsimp only [y']
      have h1 : x + t • (w + c • n) - Q = (x - Q) + t • w + (t * c) • n := by
        rw [smul_add, smul_smul]; abel
      rw [h1, inner_add_left, inner_add_left, real_inner_smul_left, hw_orth, mul_zero, add_zero,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow, mul_one, add_smul]
      abel
    have hnorm_drop : ∀ (x : EuclideanSpace ℝ (Fin d)) (t : ℝ),
        ‖y' x‖ ≤ ρ → ‖y' x - y' P‖ < ρ / 4 → 0 < t → t < ρ / 2 → ‖y' x + t • w‖ < ρ :=
      fun x t hx_le hx_near ht0 ht_hi ↦ by
        have hdot : ⟪y' x, w⟫_ℝ ≤ -(3 / 4) * ρ := by
          have h1 : ⟪y' x, w⟫_ℝ = ⟪y' P, w⟫_ℝ + ⟪y' x - y' P, w⟫_ℝ := by
            rw [inner_sub_left (y' x) (y' P) w]; ring
          have h2 : ⟪y' x - y' P, w⟫_ℝ ≤ ‖y' x - y' P‖ * ‖w‖ := real_inner_le_norm _ _
          rw [hw_norm, mul_one] at h2
          linarith
        have hsq : ‖y' x + t • w‖ ^ 2 < ρ ^ 2 := by
          rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht0.le, hw_norm, mul_one,
            real_inner_smul_right]
          have hle2 : ‖y' x‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx_le 2
          nlinarith
        nlinarith [norm_nonneg (y' x + t • w)]
    have hφ_shift : ∀ (x : EuclideanSpace ℝ (Fin d)) (t c : ℝ), 0 ≤ t →
        |φ (x + t • (w + c • n) - Q) - φ (x - Q)| ≤ Λ₀ * t := fun x t c ht0 ↦ by
      have h1 : x + t • (w + c • n) - Q = ((x - Q) + t • w) + (t * c) • n := by
        rw [smul_add, smul_smul]; abel
      rw [h1, hinv]
      have hd := hlip.dist_le_mul ((x - Q) + t • w) (x - Q)
      rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0,
        hw_norm, mul_one, Real.coe_toNNReal _ hΛ₀] at hd
      exact hd
    have hdot_shift : ∀ (x : EuclideanSpace ℝ (Fin d)) (t c : ℝ),
        ⟪x + t • (w + c • n) - Q, n⟫_ℝ = ⟪x - Q, n⟫_ℝ + t * c := fun x t c ↦ by
      have h1 : x + t • (w + c • n) - Q = (x - Q) + t • w + (t * c) • n := by
        rw [smul_add, smul_smul]; abel
      rw [h1, inner_add_left, inner_add_left, real_inner_smul_left, hw_orth, mul_zero, add_zero,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
    by_cases hs_half : s P < h / 2
    · have hopen : IsOpen {x : EuclideanSpace ℝ (Fin d) |
          ‖y' x - y' P‖ < ρ / 4 ∧ s x < 3 * h / 4} :=
        (isOpen_lt (hy'_cont.sub continuous_const).norm continuous_const).inter
          (isOpen_lt hs_cont continuous_const)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hopen P
        ⟨by simp [hρ], by linarith⟩
      let r : ℝ := min (δ / 2) (min (ρ / 2) (h / (4 * (2 * Λ₀ + 1))))
      have hr : 0 < r := by dsimp only [r]; positivity
      refine ⟨r, w + (Λ₀ + 1) • n, hr, fun x hx t ht ↦ ?_⟩
      have hx_C : x ∈ closure C := closure_mono inter_subset_left hx
      have hx_cb : x ∈ Metric.closedBall P r :=
        closure_minimal (inter_subset_right.trans Metric.ball_subset_closedBall)
          Metric.isClosed_closedBall hx
      have hx_ball : x ∈ Metric.ball P δ :=
        Metric.closedBall_subset_ball (by
          have : r ≤ δ / 2 := min_le_left _ _
          linarith) hx_cb
      obtain ⟨hx_near, hx_s⟩ := hδ hx_ball
      obtain ⟨hx_le, hs0, _⟩ := hcl_C x hx_C
      have ht_ρ : t < ρ / 2 := ht.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have ht_h : t * (2 * Λ₀ + 1) < h / 4 := by
        have hlt := ht.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        have hden : (0 : ℝ) < 4 * (2 * Λ₀ + 1) := by positivity
        have hmul := (lt_div_iff₀ hden).mp hlt
        linarith
      have hφ_err := abs_le.mp (hφ_shift x t (Λ₀ + 1) ht.1.le)
      have hdot_eq := hdot_shift x t (Λ₀ + 1)
      refine ⟨by change ‖y' (x + t • (w + (Λ₀ + 1) • n))‖ < ρ
                 rw [hy'_move]; exact hnorm_drop x t hx_le hx_near ht.1 ht_ρ, ?_, ?_⟩
      · dsimp only [s] at hs0; linarith [ht.1]
      · dsimp only [s] at hx_s; linarith
    · have hopen : IsOpen {x : EuclideanSpace ℝ (Fin d) |
          ‖y' x - y' P‖ < ρ / 4 ∧ h / 4 < s x} :=
        (isOpen_lt (hy'_cont.sub continuous_const).norm continuous_const).inter
          (isOpen_lt continuous_const hs_cont)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hopen P
        ⟨by simp [hρ], by linarith⟩
      let r : ℝ := min (δ / 2) (min (ρ / 2) (h / (4 * (2 * Λ₀ + 1))))
      have hr : 0 < r := by dsimp only [r]; positivity
      refine ⟨r, w + (-(Λ₀ + 1)) • n, hr, fun x hx t ht ↦ ?_⟩
      have hx_C : x ∈ closure C := closure_mono inter_subset_left hx
      have hx_cb : x ∈ Metric.closedBall P r :=
        closure_minimal (inter_subset_right.trans Metric.ball_subset_closedBall)
          Metric.isClosed_closedBall hx
      have hx_ball : x ∈ Metric.ball P δ :=
        Metric.closedBall_subset_ball (by
          have : r ≤ δ / 2 := min_le_left _ _
          linarith) hx_cb
      obtain ⟨hx_near, hx_s⟩ := hδ hx_ball
      obtain ⟨hx_le, _, hsh⟩ := hcl_C x hx_C
      have ht_ρ : t < ρ / 2 := ht.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have ht_h : t * (2 * Λ₀ + 1) < h / 4 := by
        have hlt := ht.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        have hden : (0 : ℝ) < 4 * (2 * Λ₀ + 1) := by positivity
        have hmul := (lt_div_iff₀ hden).mp hlt
        linarith
      have hφ_err := abs_le.mp (hφ_shift x t (-(Λ₀ + 1)) ht.1.le)
      have hdot_eq := hdot_shift x t (-(Λ₀ + 1))
      refine ⟨by change ‖y' (x + t • (w + (-(Λ₀ + 1)) • n))‖ < ρ
                 rw [hy'_move]; exact hnorm_drop x t hx_le hx_near ht.1 ht_ρ, ?_, ?_⟩
      · dsimp only [s] at hx_s; linarith
      · dsimp only [s] at hsh; linarith [ht.1]

end LocalInwardTranslation

/-! ### 2. Compactly Supported Lipschitz Density in `ℱ₀(D)` -/

section DomainCcLipDensity

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma lipschitzWith_partition_piece {m : ℕ} (x₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (ρ : Fin m → ℝ) (hρ : ∀ i, 0 < ρ i) {c₀ : ℝ} (hc₀ : 0 < c₀) (i : Fin m) :
    let g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ := fun j x ↦ max 0 ((3 / 4) * ρ j - ‖x - x₀ j‖)
    let η : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ g i x / max c₀ (∑ j : Fin m, g j x)
    (∃ K : ℝ≥0, LipschitzWith K η) ∧ (∀ x, 0 ≤ η x) ∧ (∀ x, η x ≤ 1) ∧
      tsupport η ⊆ Metric.closedBall (x₀ i) ((3 / 4) * ρ i) := by
  intro g η
  have hg_nn : ∀ j x, 0 ≤ g j x := fun j x ↦ le_max_left _ _
  have hg_le : ∀ j x, g j x ≤ (3 / 4) * ρ j := fun j x ↦
    max_le (by linarith [hρ j]) (by linarith [norm_nonneg (x - x₀ j)])
  have hg_lip : ∀ j, LipschitzWith 1 (g j) := fun j ↦ by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
    have hmax : |max (0 : ℝ) ((3 / 4) * ρ j - ‖a - x₀ j‖) -
        max 0 ((3 / 4) * ρ j - ‖b - x₀ j‖)| ≤
        |((3 / 4) * ρ j - ‖a - x₀ j‖) - ((3 / 4) * ρ j - ‖b - x₀ j‖)| := by
      rw [max_comm 0 _, max_comm 0 _]
      exact abs_max_sub_max_le_abs _ _ 0
    refine hmax.trans ?_
    have hsub : ((3 / 4) * ρ j - ‖a - x₀ j‖) - ((3 / 4) * ρ j - ‖b - x₀ j‖) =
        ‖b - x₀ j‖ - ‖a - x₀ j‖ := by ring
    rw [hsub]
    calc |‖b - x₀ j‖ - ‖a - x₀ j‖|
        ≤ ‖(b - x₀ j) - (a - x₀ j)‖ := abs_norm_sub_norm_le _ _
      _ = ‖a - b‖ := by rw [sub_sub_sub_cancel_right, norm_sub_rev]
  have hS_lip : LipschitzWith (m : ℝ≥0) (fun x ↦ max c₀ (∑ j : Fin m, g j x)) := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_natCast]
    have hmax : |max c₀ (∑ j : Fin m, g j a) - max c₀ (∑ j : Fin m, g j b)| ≤
        |(∑ j : Fin m, g j a) - (∑ j : Fin m, g j b)| := by
      rw [max_comm c₀ _, max_comm c₀ _]
      exact abs_max_sub_max_le_abs _ _ c₀
    refine hmax.trans ?_
    rw [← Finset.sum_sub_distrib]
    calc |∑ j : Fin m, (g j a - g j b)|
        ≤ ∑ j : Fin m, |g j a - g j b| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin m, ‖a - b‖ := Finset.sum_le_sum fun j _ ↦ by
          simpa [Real.dist_eq, dist_eq_norm] using (hg_lip j).dist_le_mul a b
      _ = (m : ℝ) * ‖a - b‖ := by simp
  have hη_lip : ∃ K : ℝ≥0, LipschitzWith K η := by
    let C : ℝ := c₀⁻¹ + ((3 / 4) * ρ i) * (m : ℝ) * c₀⁻¹ ^ 2
    have hC : 0 ≤ C := by dsimp only [C]; have := hρ i; positivity
    refine ⟨C.toNNReal, LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hC]
    set Da := max c₀ (∑ j : Fin m, g j a)
    set Db := max c₀ (∑ j : Fin m, g j b)
    have hDa : c₀ ≤ Da := le_max_left _ _
    have hDb : c₀ ≤ Db := le_max_left _ _
    have hDa_pos : 0 < Da := hc₀.trans_le hDa
    have hDb_pos : 0 < Db := hc₀.trans_le hDb
    have hdiff : η a - η b = (g i a - g i b) / Da + g i b * (Db - Da) / (Da * Db) := by
      dsimp only [η]; field_simp [hDa_pos.ne', hDb_pos.ne']; ring
    rw [hdiff]
    have h1 : |(g i a - g i b) / Da| ≤ c₀⁻¹ * ‖a - b‖ := by
      rw [abs_div, abs_of_pos hDa_pos, div_eq_inv_mul]
      have hg_ab : |g i a - g i b| ≤ ‖a - b‖ := by
        simpa [Real.dist_eq, dist_eq_norm] using (hg_lip i).dist_le_mul a b
      exact mul_le_mul ((inv_le_inv₀ hDa_pos hc₀).mpr hDa) hg_ab (abs_nonneg _)
        (inv_nonneg.mpr hc₀.le)
    have h2 : |g i b * (Db - Da) / (Da * Db)| ≤
        ((3 / 4) * ρ i) * (m : ℝ) * c₀⁻¹ ^ 2 * ‖a - b‖ := by
      rw [abs_div, abs_mul, abs_of_nonneg (hg_nn i b), abs_of_pos (mul_pos hDa_pos hDb_pos),
        div_eq_mul_inv]
      have hD_ab : |Db - Da| ≤ (m : ℝ) * ‖a - b‖ := by
        rw [abs_sub_comm]
        simpa [Real.dist_eq, dist_eq_norm, NNReal.coe_natCast] using hS_lip.dist_le_mul a b
      have hinv : (Da * Db)⁻¹ ≤ c₀⁻¹ ^ 2 := by
        rw [sq, ← mul_inv]
        exact (inv_le_inv₀ (mul_pos hDa_pos hDb_pos) (mul_pos hc₀ hc₀)).mpr
          (mul_le_mul hDa hDb hc₀.le hDa_pos.le)
      have hnum : g i b * |Db - Da| ≤ ((3 / 4) * ρ i) * ((m : ℝ) * ‖a - b‖) :=
        mul_le_mul (hg_le i b) hD_ab (abs_nonneg _) (by linarith [hρ i])
      calc g i b * |Db - Da| * (Da * Db)⁻¹
          ≤ ((3 / 4) * ρ i) * ((m : ℝ) * ‖a - b‖) * c₀⁻¹ ^ 2 :=
            mul_le_mul hnum hinv (inv_nonneg.mpr (mul_pos hDa_pos hDb_pos).le) (by
              have := hρ i; positivity)
        _ = ((3 / 4) * ρ i) * (m : ℝ) * c₀⁻¹ ^ 2 * ‖a - b‖ := by ring
    calc |(g i a - g i b) / Da + g i b * (Db - Da) / (Da * Db)|
        ≤ |(g i a - g i b) / Da| + |g i b * (Db - Da) / (Da * Db)| := abs_add_le _ _
      _ ≤ c₀⁻¹ * ‖a - b‖ + ((3 / 4) * ρ i) * (m : ℝ) * c₀⁻¹ ^ 2 * ‖a - b‖ := add_le_add h1 h2
      _ = C * ‖a - b‖ := by dsimp only [C]; ring
  have hη_nn : ∀ x, 0 ≤ η x := fun x ↦
    div_nonneg (hg_nn i x) (hc₀.le.trans (le_max_left _ _))
  have hη_le : ∀ x, η x ≤ 1 := fun x ↦ by
    refine (div_le_one (hc₀.trans_le (le_max_left _ _))).mpr ?_
    exact (Finset.single_le_sum (f := fun j : Fin m ↦ g j x)
      (fun j _ ↦ hg_nn j x) (Finset.mem_univ i)).trans (le_max_right _ _)
  have hη_supp : tsupport η ⊆ Metric.closedBall (x₀ i) ((3 / 4) * ρ i) := by
    refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
    rw [Function.mem_support] at hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    by_contra hgt
    push Not at hgt
    have hg0 : g i x = 0 := max_eq_left (by linarith)
    exact hx (by dsimp only [η]; rw [hg0, zero_div])
  exact ⟨hη_lip, hη_nn, hη_le, hη_supp⟩

private lemma approx_translated_mollify (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D)
    {M r : ℝ} (hr : 0 < r) {v_dir : EuclideanSpace ℝ (Fin d)}
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_bdd : ∀ x, |w x| ≤ M) (hw_supp : HasCompactSupport w)
    (hw_Lp : MemLp w 2 volume)
    (hw_dom : w ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hw_inward : ∀ x ∈ tsupport w, ∀ t ∈ Ioo (0 : ℝ) r, x + t • v_dir ∈ D)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (K : ℝ≥0),
      HasCompactSupport f ∧ tsupport f ⊆ D ∧ LipschitzWith K f ∧
      ((∀ x, 0 ≤ w x) → ∀ x, 0 ≤ f x) ∧
      ∫ x, (f x - w x) ^ 2 < δ ^ 2 ∧
      radialJumpEnergy β α ψ (fun x ↦ f x - w x) < δ ^ 2 := by
  have hL2_tr : Tendsto (fun t : ℝ ↦ ∫ x, (w (x + (-t) • v_dir) - w x) ^ 2) (nhds 0) (nhds 0) := by
    have h0 := hw_Lp.tendsto_eLpNorm_comp_add_sub (by norm_num) (by norm_num)
    have hcont : Continuous (fun t : ℝ ↦ (-t) • v_dir) := continuous_neg.smul continuous_const
    have h1 := h0.comp (hcont.tendsto 0 |>.mono_right (by simp))
    have h2 : Tendsto (fun t : ℝ ↦
        (eLpNorm (fun x ↦ w (x + (-t) • v_dir) - w x) 2 volume).toReal ^ 2) (nhds 0) (nhds 0) := by
      simpa using ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h1).pow 2
    refine h2.congr fun t ↦ ?_
    have hmp := measurePreserving_add_right volume ((-t) • v_dir)
    have ht_Lp : MemLp (fun x ↦ w (x + (-t) • v_dir)) 2 volume :=
      hw_Lp.comp_measurePreserving hmp
    have hsub_Lp : MemLp (fun x ↦ w (x + (-t) • v_dir) - w x) 2 volume := ht_Lp.sub hw_Lp
    have hnorm : ‖hsub_Lp.toLp _‖ ^ 2 =
        (eLpNorm (fun x ↦ w (x + (-t) • v_dir) - w x) 2 volume).toReal ^ 2 := by
      rw [Lp.norm_toLp]
    rw [← hnorm, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hsub_Lp.coeFn_toLp] with x hx
    rw [RCLike.inner_apply, conj_trivial, hx, sq]
  have hE_tr : Tendsto (fun t : ℝ ↦
      radialJumpEnergy β α ψ (fun x ↦ w (x + (-t) • v_dir) - w x)) (nhds 0) (nhds 0) := by
    have hcont : Continuous (fun t : ℝ ↦ (-t) • v_dir) := continuous_neg.smul continuous_const
    exact (tendsto_radialJumpEnergy_translate_sub hadm hw_dom).comp
      (hcont.tendsto 0 |>.mono_right (by simp))
  have hδ4 : 0 < δ ^ 2 / 4 := by positivity
  have hev_t := ((hL2_tr.eventually (gt_mem_nhds hδ4)).and
    (hE_tr.eventually (gt_mem_nhds hδ4))).and (Iio_mem_nhds hr)
  obtain ⟨ε_t, hε_t, hε_ball⟩ := Metric.eventually_nhds_iff.mp hev_t
  set t₀ : ℝ := min (ε_t / 2) (r / 2)
  have ht₀_pos : 0 < t₀ := by dsimp only [t₀]; positivity
  have ht₀_lt_r : t₀ < r := (min_le_right _ _).trans_lt (half_lt_self hr)
  have ht₀_ball : dist t₀ 0 < ε_t := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hε_t)
  obtain ⟨⟨ht₀_L2, ht₀_E⟩, _⟩ := hε_ball ht₀_ball
  let w_t : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ w (x + (-t₀) • v_dir)
  have hwt_bdd : ∀ x, |w_t x| ≤ M := fun x ↦ hw_bdd _
  have hwt_Lp : MemLp w_t 2 volume :=
    hw_Lp.comp_measurePreserving (measurePreserving_add_right volume ((-t₀) • v_dir))
  have hwt_dom : w_t ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ :=
    mem_nonlocalEuclideanDirichletDomain_comp_add hadm hw_dom ((-t₀) • v_dir)
  have hwt_tsupp_sub : tsupport w_t ⊆ (fun x ↦ x + t₀ • v_dir) '' tsupport w := by
    have hclosed : IsClosed ((fun x ↦ x + t₀ • v_dir) '' tsupport w) :=
      (hw_supp.isCompact.image (continuous_id.add continuous_const)).isClosed
    refine closure_minimal (fun x hx ↦ ?_) hclosed
    refine ⟨x + (-t₀) • v_dir, subset_closure hx, ?_⟩
    dsimp only; rw [neg_smul, neg_add_cancel_right]
  have hwt_supp : HasCompactSupport w_t :=
    HasCompactSupport.of_support_subset_isCompact
      (hw_supp.isCompact.image (continuous_id.add continuous_const))
      (subset_closure.trans hwt_tsupp_sub)
  have hwt_sub_D : tsupport w_t ⊆ D := fun x hx ↦ by
    obtain ⟨y, hy, rfl⟩ := hwt_tsupp_sub hx
    exact hw_inward y hy t₀ ⟨ht₀_pos, ht₀_lt_r⟩
  obtain ⟨σ, hσ_pos, hσ_sub⟩ := hwt_supp.isCompact.exists_cthickening_subset_open hD_open hwt_sub_D
  let φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ContDiffBump.shrinking one_pos
  have hφ_rOut : Tendsto (fun n : ℕ ↦ (φ n).rOut) atTop (nhds 0) :=
    ContDiffBump.tendsto_rOut_shrinking one_pos
  have hL2_moll : Tendsto (fun n : ℕ ↦
      ∫ x, (((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w_t) x - w_t x) ^ 2)
      atTop (nhds 0) := by
    have h0 := TauCeti.tendsto_eLpNorm_normed_convolution_sub (p := 2) (by norm_num) hφ_rOut hwt_Lp
    have h1 : Tendsto (fun n : ℕ ↦
        (eLpNorm ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w_t - w_t) 2
          volume).toReal ^ 2) atTop (nhds 0) := by
      simpa using ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h0).pow 2
    refine h1.congr fun n ↦ ?_
    have hm_Lp : MemLp
        ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w_t - w_t) 2 volume := by
      have hconv_Lp : MemLp
          ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w_t) 2 volume :=
        (TauCeti.normedBumpLp (F := ℝ) (p := 2) (by norm_num) (φ n) volume
          (hwt_Lp.toLp w_t) |> Lp.memLp).ae_eq
          (TauCeti.normedBumpLp_ae_eq_convolution (by norm_num) (φ n) hwt_Lp)
      exact hconv_Lp.sub hwt_Lp
    have hnorm : ‖hm_Lp.toLp _‖ ^ 2 =
        (eLpNorm ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w_t - w_t) 2
          volume).toReal ^ 2 := by
      rw [Lp.norm_toLp]
    rw [← hnorm, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hm_Lp.coeFn_toLp] with x hx
    simp [hx, sq]
  have htr_wt : Tendsto (fun z : EuclideanSpace ℝ (Fin d) ↦
      radialJumpEnergy β α ψ (fun x ↦ w_t (x - z) - w_t x)) (nhds 0) (nhds 0) := by
    have h := (tendsto_radialJumpEnergy_translate_sub hadm hwt_dom).comp
      (continuous_neg.tendsto (0 : EuclideanSpace ℝ (Fin d)) |>.mono_right (by simp))
    refine h.congr fun z ↦ ?_
    simp only [Function.comp_apply, sub_eq_add_neg]
  obtain ⟨r_m, hr_m, hr_ball⟩ := Metric.tendsto_nhds_nhds.mp htr_wt (δ ^ 2 / 8) (by positivity)
  have hev_n := ((hL2_moll.eventually (gt_mem_nhds hδ4)).and
    (hφ_rOut.eventually (gt_mem_nhds hr_m))).and (hφ_rOut.eventually (gt_mem_nhds hσ_pos))
  obtain ⟨n, ⟨hn_L2, hn_rm⟩, hn_σ⟩ := hev_n.exists
  have hball_wt : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (φ n).rOut,
      radialJumpEnergy β α ψ (fun x ↦ w_t (x - z) - w_t x) ≤ δ ^ 2 / 8 := fun z hz ↦ by
    have hz_r : dist z 0 < r_m := (Metric.mem_ball.mp hz).trans hn_rm
    have hdist := hr_ball hz_r
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (radialJumpEnergy_nonneg hadm.hasTemperingProfile _)]
      at hdist
    exact hdist.le
  obtain ⟨hf_supp, ⟨K, hf_lip⟩, hf_E⟩ := radialJumpEnergy_mollify_sub_le hadm
    (by positivity) hwt_bdd hwt_supp hwt_dom (φ n) hball_wt
  let f : EuclideanSpace ℝ (Fin d) → ℝ :=
    (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w_t
  have hf_sub_D : tsupport f ⊆ D := by
    have h1 := (φ n).tsupport_normed_convolution_subset (μ := volume) (g := w_t)
    refine h1.trans (fun x hx ↦ hσ_sub ?_)
    obtain ⟨z, hz, y, hy, rfl⟩ := Set.mem_add.mp hx
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    refine Metric.mem_cthickening_of_dist_le (z + y) y σ (tsupport w_t) hy ?_
    rw [dist_eq_norm, add_sub_cancel_right]
    exact hz.trans hn_σ.le
  have hf_nn : (∀ x, 0 ≤ w x) → ∀ x, 0 ≤ f x := fun hwnn x ↦ by
    change 0 ≤ ∫ y, (φ n).normed volume y * w_t (x - y)
    exact integral_nonneg fun y ↦ mul_nonneg ((φ n).nonneg_normed y) (hwnn _)
  have hf_Lp : MemLp f 2 volume := by
    have hsq : Integrable (fun x ↦ f x ^ 2) volume :=
      (hf_lip.continuous.pow 2).integrable_of_hasCompactSupport
        (hf_supp.comp_left (zero_pow two_ne_zero))
    exact (memLp_two_iff_integrable_sq hf_lip.continuous.aestronglyMeasurable).mpr hsq
  have hL2_tot : ∫ x, (f x - w x) ^ 2 < δ ^ 2 := by
    have hint1 : Integrable (fun x ↦ (f x - w_t x) ^ 2) volume := (hf_Lp.sub hwt_Lp).integrable_sq
    have hint2 : Integrable (fun x ↦ (w_t x - w x) ^ 2) volume := (hwt_Lp.sub hw_Lp).integrable_sq
    have hint_tot : Integrable (fun x ↦ (f x - w x) ^ 2) volume := (hf_Lp.sub hw_Lp).integrable_sq
    have hle : ∫ x, (f x - w x) ^ 2 ≤
        2 * (∫ x, (f x - w_t x) ^ 2) + 2 * (∫ x, (w_t x - w x) ^ 2) := by
      have hpt : ∀ x, (f x - w x) ^ 2 ≤ 2 * (f x - w_t x) ^ 2 + 2 * (w_t x - w x) ^ 2 := fun x ↦ by
        nlinarith [sq_nonneg ((f x - w_t x) - (w_t x - w x))]
      calc ∫ x, (f x - w x) ^ 2
          ≤ ∫ x, (2 * (f x - w_t x) ^ 2 + 2 * (w_t x - w x) ^ 2) :=
            integral_mono hint_tot ((hint1.const_mul 2).add (hint2.const_mul 2)) hpt
        _ = 2 * (∫ x, (f x - w_t x) ^ 2) + 2 * (∫ x, (w_t x - w x) ^ 2) := by
            rw [integral_add (hint1.const_mul 2) (hint2.const_mul 2),
              integral_const_mul, integral_const_mul]
    linarith [hn_L2, ht₀_L2]
  have hE_tot : radialJumpEnergy β α ψ (fun x ↦ f x - w x) < δ ^ 2 := by
    have hf_dom :=
      mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hadm Set.univ hf_supp hf_lip
    have h1_dom := mem_nonlocalEuclideanDirichletDomain_sub hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff hf_dom hwt_dom
    have h2_dom := mem_nonlocalEuclideanDirichletDomain_sub hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff hwt_dom hw_dom
    have heq : (fun x ↦ f x - w x) = fun x ↦ (f x - w_t x) + (w_t x - w x) := by ext x; ring
    rw [heq]
    have hle := radialJumpEnergy_add_le hadm h1_dom h2_dom
    linarith [hf_E, ht₀_E]
  exact ⟨f, K, hf_supp, hf_sub_D, hf_lip, hf_nn, hL2_tot, hE_tot⟩

private lemma approx_bounded_compact_in_domain (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : HasLocalInwardTranslation D)
    {M R : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_bdd : ∀ x, |u x| ≤ M)
    (hu_zero : ∀ x, x ∉ D ∩ Metric.closedBall 0 (2 * R) → u x = 0)
    (hu_Lp : MemLp u 2 volume)
    (hu_dom : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (v : EuclideanSpace ℝ (Fin d) → ℝ) (K : ℝ≥0),
      HasCompactSupport v ∧ tsupport v ⊆ D ∧ LipschitzWith K v ∧
      ((∀ x, 0 ≤ u x) → ∀ x, 0 ≤ v x) ∧
      ∫ x, (v x - u x) ^ 2 < δ ^ 2 ∧
      radialJumpEnergy β α ψ (fun x ↦ v x - u x) < δ ^ 2 := by
  let K₀ : Set (EuclideanSpace ℝ (Fin d)) := closure (D ∩ Metric.closedBall 0 (2 * R))
  have hK₀_comp : IsCompact K₀ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * R)).of_isClosed_subset
      isClosed_closure (closure_minimal inter_subset_right Metric.isClosed_closedBall)
  by_cases hK₀_empty : K₀ = ∅
  · have hu0 : ∀ x, u x = 0 := fun x ↦ by
      refine hu_zero x fun hx ↦ ?_
      have : x ∈ K₀ := subset_closure hx
      rw [hK₀_empty] at this
      exact this
    refine ⟨0, 0, HasCompactSupport.zero, by simp, LipschitzWith.const 0,
      fun _ _ ↦ le_rfl, ?_, ?_⟩
    · have hzero : ∀ x, (0 - u x) ^ 2 = 0 := fun x ↦ by simp [hu0 x]
      simp_rw [Pi.zero_apply, hzero, integral_zero]
      positivity
    · have hsub : (fun x ↦ (0 : EuclideanSpace ℝ (Fin d) → ℝ) x - u x) = 0 := by
        ext x; simp [hu0 x]
      rw [hsub]
      have h0 : radialJumpEnergy β α ψ (0 : EuclideanSpace ℝ (Fin d) → ℝ) = 0 := by
        rw [radialJumpEnergy_def]; simp
      rw [h0]; positivity
  have hlocal : ∀ x : EuclideanSpace ℝ (Fin d), ∃ (ρ r : ℝ) (v_dir : EuclideanSpace ℝ (Fin d)),
      0 < ρ ∧ 0 < r ∧ (x ∈ K₀ → ∀ y ∈ closure (D ∩ Metric.ball x ρ), ∀ t ∈ Ioo (0 : ℝ) r,
        y + t • v_dir ∈ D) := fun x ↦ by
    by_cases hx : x ∈ K₀
    · by_cases hxD : x ∈ D
      · obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hD.isOpen x hxD
        refine ⟨ρ / 2, 1, 0, by positivity, one_pos, fun _ y hy t _ ↦ ?_⟩
        have hy_cb : y ∈ Metric.closedBall x (ρ / 2) :=
          closure_minimal (inter_subset_right.trans Metric.ball_subset_closedBall)
            Metric.isClosed_closedBall hy
        rw [smul_zero, add_zero]
        exact hball (Metric.closedBall_subset_ball (half_lt_self hρ) hy_cb)
      · have hx_fr : x ∈ frontier D := by
          refine ⟨(closure_mono inter_subset_left) hx, ?_⟩
          simpa [hD.isOpen.interior_eq] using hxD
        obtain ⟨r, v_dir, hr, hin⟩ := hD.2 x hx_fr
        exact ⟨r, r, v_dir, hr, hr, fun _ ↦ hin⟩
    · exact ⟨1, 1, 0, one_pos, one_pos, fun h ↦ absurd h hx⟩
  choose ρf rf vf hρf hrf hinf using hlocal
  have hcover : K₀ ⊆ ⋃ x ∈ K₀, Metric.ball x (ρf x / 2) := fun x hx ↦
    Set.mem_biUnion hx (Metric.mem_ball_self (half_pos (hρf x)))
  obtain ⟨F, hFK₀, hFfin, hFcov⟩ := hK₀_comp.elim_finite_subcover_image
    (fun x _ ↦ Metric.isOpen_ball) hcover
  let Fs : Finset (EuclideanSpace ℝ (Fin d)) := hFfin.toFinset
  have hFs_ne : Fs.Nonempty := by
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hK₀_empty
    obtain ⟨y, hyF, _⟩ := Set.mem_iUnion₂.mp (hFcov hx)
    exact ⟨y, hFfin.mem_toFinset.mpr hyF⟩
  let e : Fin Fs.card ≃ Fs := Fs.equivFin.symm
  let m : ℕ := Fs.card
  have hm_pos : 0 < m := Finset.card_pos.mpr hFs_ne
  let xc : Fin m → EuclideanSpace ℝ (Fin d) := fun i ↦ (e i).1
  have hxc : ∀ i, xc i ∈ K₀ := fun i ↦ hFK₀ (hFfin.mem_toFinset.mp (e i).2)
  let ρc : Fin m → ℝ := fun i ↦ ρf (xc i)
  let rc : Fin m → ℝ := fun i ↦ rf (xc i)
  let vc : Fin m → EuclideanSpace ℝ (Fin d) := fun i ↦ vf (xc i)
  have hρc : ∀ i, 0 < ρc i := fun i ↦ hρf _
  have hrc : ∀ i, 0 < rc i := fun i ↦ hrf _
  let g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ := fun j x ↦ max 0 ((3 / 4) * ρc j - ‖x - xc j‖)
  let S : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑ j : Fin m, g j x
  have hS_cont : Continuous S := by
    have hsum : ∀ s : Finset (Fin m), Continuous (fun x ↦ ∑ j ∈ s, g j x) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        have hga : Continuous (g a) :=
          continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).norm)
        have heq : (fun x ↦ ∑ j ∈ insert a s, g j x) = fun x ↦ g a x + ∑ j ∈ s, g j x := by
          ext x; exact Finset.sum_insert ha
        rw [heq]
        exact hga.add ih
    exact hsum Finset.univ
  have hS_pos : ∀ x ∈ K₀, 0 < S x := fun x hx ↦ by
    obtain ⟨y, hyF, hyb⟩ := Set.mem_iUnion₂.mp (hFcov hx)
    let i : Fin m := e.symm ⟨y, hFfin.mem_toFinset.mpr hyF⟩
    have hxi : xc i = y := by dsimp only [xc, i]; simp
    have hgi : 0 < g i x := by
      dsimp only [g, ρc]
      rw [Metric.mem_ball, dist_eq_norm] at hyb
      have hlt : ‖x - xc i‖ < (3 / 4) * ρf (xc i) := by
        have hpos := hρf (xc i)
        have : ‖x - xc i‖ < ρf (xc i) / 2 := by simpa only [hxi] using hyb
        linarith
      exact lt_max_of_lt_right (sub_pos.mpr hlt)
    exact lt_of_lt_of_le hgi
      (Finset.single_le_sum (f := fun j : Fin m ↦ g j x) (fun j _ ↦ le_max_left _ _)
        (Finset.mem_univ i))
  obtain ⟨x_min, hx_min, hmin⟩ := hK₀_comp.exists_isMinOn
    (Set.nonempty_iff_ne_empty.mpr hK₀_empty) hS_cont.continuousOn
  set c₀ : ℝ := S x_min
  have hc₀ : 0 < c₀ := hS_pos x_min hx_min
  let η : Fin m → EuclideanSpace ℝ (Fin d) → ℝ := fun i x ↦ g i x / max c₀ (S x)
  have hη_props : ∀ i : Fin m, (∃ K : ℝ≥0, LipschitzWith K (η i)) ∧ (∀ x, 0 ≤ η i x) ∧
      (∀ x, η i x ≤ 1) ∧ tsupport (η i) ⊆ Metric.closedBall (xc i) ((3 / 4) * ρc i) := fun i ↦
    lipschitzWith_partition_piece xc ρc hρc hc₀ i
  have hη_sum : ∀ x ∈ K₀, ∑ i : Fin m, η i x = 1 := fun x hx ↦ by
    have hge : c₀ ≤ S x := hmin hx
    have hmax : max c₀ (S x) = S x := max_eq_right hge
    dsimp only [η]
    simp_rw [hmax, ← Finset.sum_div]
    exact div_self (hc₀.trans_le hge).ne'
  let w : Fin m → EuclideanSpace ℝ (Fin d) → ℝ := fun i x ↦ η i x * u x
  have hu_eq_sum : ∀ x, u x = ∑ i : Fin m, w i x := fun x ↦ by
    by_cases hx : x ∈ D ∩ Metric.closedBall 0 (2 * R)
    · have hxK : x ∈ K₀ := subset_closure hx
      dsimp only [w]
      rw [← Finset.sum_mul, hη_sum x hxK, one_mul]
    · simp [w, hu_zero x hx]
  have hw_approx : ∀ i : Fin m, ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (K : ℝ≥0),
      HasCompactSupport f ∧ tsupport f ⊆ D ∧ LipschitzWith K f ∧
      ((∀ x, 0 ≤ u x) → ∀ x, 0 ≤ f x) ∧
      ∫ x, (f x - w i x) ^ 2 < (δ / (m : ℝ)) ^ 2 ∧
      radialJumpEnergy β α ψ (fun x ↦ f x - w i x) < (δ / (m : ℝ)) ^ 2 := fun i ↦ by
    obtain ⟨⟨Kη, hη_lip⟩, hη_nn, hη_le, hη_supp⟩ := hη_props i
    have hw_pair := mem_nonlocalEuclideanDirichletDomain_mul_lip hadm zero_le_one hη_lip
      (fun x ↦ by rw [abs_of_nonneg (hη_nn x)]; exact hη_le x) hu_Lp hu_dom
    have hw_bdd : ∀ x, |w i x| ≤ M := fun x ↦ by
      dsimp only [w]
      rw [abs_mul, abs_of_nonneg (hη_nn x)]
      exact (mul_le_mul_of_nonneg_right (hη_le x) (abs_nonneg _)).trans
        (by simpa using hu_bdd x)
    have hw_tsupp : tsupport (w i) ⊆ closure (D ∩ Metric.ball (xc i) (ρc i)) := by
      refine closure_minimal (fun x hx ↦ subset_closure ?_) isClosed_closure
      rw [Function.mem_support] at hx
      have hη0 : η i x ≠ 0 := left_ne_zero_of_mul hx
      have hu0 : u x ≠ 0 := right_ne_zero_of_mul hx
      have hxD : x ∈ D := by
        by_contra hnot
        exact hu0 (hu_zero x fun h ↦ hnot h.1)
      have hxB : x ∈ Metric.ball (xc i) (ρc i) :=
        Metric.closedBall_subset_ball (by linarith [hρc i]) (hη_supp (subset_closure hη0))
      exact ⟨hxD, hxB⟩
    have hw_supp : HasCompactSupport (w i) :=
      HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (xc i) (ρc i))
        (subset_closure.trans (hw_tsupp.trans
          (closure_minimal (inter_subset_right.trans Metric.ball_subset_closedBall)
            Metric.isClosed_closedBall)))
    have hδm : 0 < δ / (m : ℝ) := div_pos hδ (Nat.cast_pos.mpr hm_pos)
    obtain ⟨f, Kf, hf_supp, hf_D, hf_lip, hf_nn, hf_L2, hf_E⟩ :=
      approx_translated_mollify hadm hD.isOpen (hrc i) (v_dir := vc i) hw_bdd hw_supp
        hw_pair.1 hw_pair.2 (fun y hy t ht ↦ hinf (xc i) (hxc i) y (hw_tsupp hy) t ht) hδm
    exact ⟨f, Kf, hf_supp, hf_D, hf_lip,
      fun hunn ↦ hf_nn (fun x ↦ mul_nonneg (hη_nn x) (hunn x)), hf_L2, hf_E⟩
  choose f Kf hf_supp hf_D hf_lip hf_nn hf_L2 hf_E using hw_approx
  let v : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑ i : Fin m, f i x
  have hv_supp : HasCompactSupport v := by
    have hcomp : IsCompact (⋃ i : Fin m, tsupport (f i)) :=
      isCompact_iUnion fun i ↦ (hf_supp i).isCompact
    refine HasCompactSupport.of_support_subset_isCompact hcomp (fun x hx ↦ ?_)
    rw [Function.mem_support] at hx
    by_contra hnot
    rw [Set.mem_iUnion] at hnot; push Not at hnot
    exact hx (Finset.sum_eq_zero fun i _ ↦ image_eq_zero_of_notMem_tsupport (hnot i))
  have hv_D : tsupport v ⊆ D := by
    have hclosed : IsClosed (⋃ i : Fin m, tsupport (f i)) :=
      isClosed_iUnion_of_finite fun i ↦ isClosed_tsupport _
    have hsub : Function.support v ⊆ ⋃ i : Fin m, tsupport (f i) := fun x hx ↦ by
      rw [Function.mem_support] at hx
      by_contra hnot
      rw [Set.mem_iUnion] at hnot; push Not at hnot
      exact hx (Finset.sum_eq_zero fun i _ ↦ image_eq_zero_of_notMem_tsupport (hnot i))
    exact (closure_minimal hsub hclosed).trans (Set.iUnion_subset hf_D)
  have hv_lip : ∃ K : ℝ≥0, LipschitzWith K v := by
    refine ⟨∑ i : Fin m, Kf i, LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_sum, Finset.sum_mul]
    dsimp only [v]
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      simpa [Real.dist_eq, dist_eq_norm] using (hf_lip i).dist_le_mul a b)
  obtain ⟨Kv, hKv⟩ := hv_lip
  have hv_nn : (∀ x, 0 ≤ u x) → ∀ x, 0 ≤ v x := fun hunn x ↦
    Finset.sum_nonneg fun i _ ↦ hf_nn i hunn x
  have hdiff_eq : ∀ x, v x - u x = ∑ i : Fin m, (f i x - w i x) := fun x ↦ by
    dsimp only [v]; rw [hu_eq_sum x, Finset.sum_sub_distrib]
  have hsq_sum : ∀ (a : Fin m → ℝ), (∑ i : Fin m, a i) ^ 2 ≤ (m : ℝ) * ∑ i : Fin m, a i ^ 2 :=
    fun a ↦ by
      have hind : ∀ s : Finset (Fin m),
          (∑ i ∈ s, a i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, a i ^ 2 := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert b s hb ih =>
          rw [Finset.sum_insert hb, Finset.sum_insert hb, Finset.card_insert_of_notMem hb,
            Nat.cast_add, Nat.cast_one]
          have hcross : 2 * a b * ∑ i ∈ s, a i ≤
              (s.card : ℝ) * a b ^ 2 + ∑ i ∈ s, a i ^ 2 := by
            rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (a b - a i)]
          nlinarith
      simpa [Finset.card_univ, Fintype.card_fin] using hind Finset.univ
  have hv_L2 : ∫ x, (v x - u x) ^ 2 < δ ^ 2 := by
    have hf_Lp : ∀ i, MemLp (f i) 2 volume := fun i ↦
      (memLp_two_iff_integrable_sq (hf_lip i).continuous.aestronglyMeasurable).mpr
        (((hf_lip i).continuous.pow 2).integrable_of_hasCompactSupport
          ((hf_supp i).comp_left (zero_pow two_ne_zero)))
    have hw_Lp : ∀ i, MemLp (w i) 2 volume := fun i ↦ by
      obtain ⟨⟨_, hη_lip⟩, hη_nn, hη_le, _⟩ := hη_props i
      exact (mem_nonlocalEuclideanDirichletDomain_mul_lip hadm zero_le_one hη_lip
        (fun x ↦ by rw [abs_of_nonneg (hη_nn x)]; exact hη_le x) hu_Lp hu_dom).1
    have hterm_int : ∀ i, Integrable (fun x ↦ (f i x - w i x) ^ 2) volume := fun i ↦
      ((hf_Lp i).sub (hw_Lp i)).integrable_sq
    have hv_Lp : MemLp v 2 volume :=
      (memLp_two_iff_integrable_sq hKv.continuous.aestronglyMeasurable).mpr
        ((hKv.continuous.pow 2).integrable_of_hasCompactSupport
          (hv_supp.comp_left (zero_pow two_ne_zero)))
    have hvu_int : Integrable (fun x ↦ (v x - u x) ^ 2) volume := (hv_Lp.sub hu_Lp).integrable_sq
    have hle : ∫ x, (v x - u x) ^ 2 ≤ (m : ℝ) * ∑ i : Fin m, ∫ x, (f i x - w i x) ^ 2 := by
      have h1 := integral_mono hvu_int
        ((integrable_finsetSum (Finset.univ : Finset (Fin m)) fun i _ ↦
          hterm_int i).const_mul (m : ℝ))
        (fun x ↦ by dsimp only; rw [hdiff_eq x]; exact hsq_sum (fun i ↦ f i x - w i x))
      rwa [integral_const_mul,
        integral_finsetSum (Finset.univ : Finset (Fin m)) fun i _ ↦ hterm_int i] at h1
    have hsum_lt : ∑ i : Fin m, ∫ x, (f i x - w i x) ^ 2 < (m : ℝ) * (δ / (m : ℝ)) ^ 2 := by
      have h1 := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin m)))
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm_pos⟩⟩) (fun i _ ↦ hf_L2 i)
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using h1
    have hmul_lt := mul_lt_mul_of_pos_left hsum_lt (Nat.cast_pos.mpr hm_pos)
    have hcancel : (m : ℝ) * ((m : ℝ) * (δ / (m : ℝ)) ^ 2) = δ ^ 2 := by
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      field_simp [hm_ne]
    linarith
  have hv_E : radialJumpEnergy β α ψ (fun x ↦ v x - u x) < δ ^ 2 := by
    have hf_dom : ∀ i, f i ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ := fun i ↦
      mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hadm Set.univ (hf_supp i) (hf_lip i)
    have hw_dom : ∀ i, w i ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ := fun i ↦ by
      obtain ⟨⟨_, hη_lip⟩, hη_nn, hη_le, _⟩ := hη_props i
      exact (mem_nonlocalEuclideanDirichletDomain_mul_lip hadm zero_le_one hη_lip
        (fun x ↦ by rw [abs_of_nonneg (hη_nn x)]; exact hη_le x) hu_Lp hu_dom).2
    have hterm_int : ∀ i, Integrable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ((f i q.1 - w i q.1) - (f i q.2 - w i q.2)) ^ 2 *
            stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖) (volume.prod volume) := fun i ↦
      (integrable_radialJumpEnergy_iff hadm ((hf_lip i).continuous.measurable.sub (hw_dom i).1)).mp
        (mem_nonlocalEuclideanDirichletDomain_sub hadm.hasTemperingProfile
          hadm.hasEllipticHolderJumpCoeff (hf_dom i) (hw_dom i))
    have hv_dom := mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hadm Set.univ hv_supp hKv
    have hvu_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ((v q.1 - u q.1) - (v q.2 - u q.2)) ^ 2 *
          stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖) (volume.prod volume) :=
      (integrable_radialJumpEnergy_iff hadm (hKv.continuous.measurable.sub hu_dom.1)).mp
        (mem_nonlocalEuclideanDirichletDomain_sub hadm.hasTemperingProfile
          hadm.hasEllipticHolderJumpCoeff hv_dom hu_dom)
    have hpt : ∀ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ((v q.1 - u q.1) - (v q.2 - u q.2)) ^ 2 *
          stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖ ≤
        (m : ℝ) * ∑ i : Fin m, ((f i q.1 - w i q.1) - (f i q.2 - w i q.2)) ^ 2 *
          stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖ := fun q ↦ by
      rw [hdiff_eq q.1, hdiff_eq q.2, ← Finset.sum_sub_distrib, ← Finset.sum_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (hsq_sum (fun i ↦ (f i q.1 - w i q.1) - (f i q.2 - w i q.2)))
        (stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile _)
    have hle : radialJumpEnergy β α ψ (fun x ↦ v x - u x) ≤
        (m : ℝ) * ∑ i : Fin m, radialJumpEnergy β α ψ (fun x ↦ f i x - w i x) := by
      rw [radialJumpEnergy_def]
      have h1 := integral_mono hvu_int
        ((integrable_finsetSum _ fun i _ ↦ hterm_int i).const_mul (m : ℝ)) hpt
      rwa [integral_const_mul, integral_finsetSum _ fun i _ ↦ hterm_int i] at h1
    have hsum_lt : ∑ i : Fin m, radialJumpEnergy β α ψ (fun x ↦ f i x - w i x) <
        (m : ℝ) * (δ / (m : ℝ)) ^ 2 := by
      have h1 := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin m)))
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm_pos⟩⟩) (fun i _ ↦ hf_E i)
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using h1
    have hmul_lt := mul_lt_mul_of_pos_left hsum_lt (Nat.cast_pos.mpr hm_pos)
    have hcancel : (m : ℝ) * ((m : ℝ) * (δ / (m : ℝ)) ^ 2) = δ ^ 2 := by
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      field_simp [hm_ne]
    linarith
  exact ⟨v, Kv, hv_supp, hv_D, hKv, hv_nn, hv_L2, hv_E⟩

private lemma approx_strictZero_in_domain (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : HasLocalInwardTranslation D)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀_Lp : MemLp u₀ 2 volume)
    (hu₀_dom : u₀ ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hu₀_zero : ∀ x, x ∉ D → u₀ x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (v : EuclideanSpace ℝ (Fin d) → ℝ) (K : ℝ≥0),
      HasCompactSupport v ∧ tsupport v ⊆ D ∧ LipschitzWith K v ∧
      ((∀ x, 0 ≤ u₀ x) → ∀ x, 0 ≤ v x) ∧
      ∫ x, (v x - u₀ x) ^ 2 < ε ∧
      nonlocalEuclideanDirichletForm β α ψ κ Set.univ (fun x ↦ v x - u₀ x) (fun x ↦ v x - u₀ x) <
        ε := by
  obtain ⟨L₃, L₄, ρ, hκ_inst⟩ := hadm.hasEllipticHolderJumpCoeff
  have hκ := hadm.hasEllipticHolderJumpCoeff
  have hL₃ : 0 < L₃ := hκ_inst.1
  set δ : ℝ := ε / (16 * max L₃ 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨hT_L2, hT_E⟩ := tendsto_truncFun_approx hadm hu₀_Lp hu₀_dom
  obtain ⟨n₁, hn₁_L2, hn₁_E⟩ :=
    ((hT_L2.eventually (gt_mem_nhds hδ)).and (hT_E.eventually (gt_mem_nhds hδ))).exists
  let u₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ truncFun (n₁ : ℝ) (u₀ x)
  have hu₁_meas : Measurable u₁ := measurable_const.max (measurable_const.min hu₀_dom.1)
  have hu₁_Lp : MemLp u₁ 2 volume :=
    hu₀_Lp.mono hu₁_meas.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        simpa only [Real.norm_eq_abs] using abs_truncFun_le_abs (Nat.cast_nonneg n₁) (u₀ x))
  have hu₁_dom : u₁ ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ :=
    mem_nonlocalEuclideanDirichletDomain_comp hadm.hasTemperingProfile hκ
      (isNormalContraction_truncFun (Nat.cast_nonneg n₁)) hu₀_dom
  obtain ⟨hC_L2, hC_E⟩ := tendsto_radialCutoff_approx hadm hu₁_Lp hu₁_dom
  obtain ⟨n₂, hn₂_L2, hn₂_E⟩ :=
    ((hC_L2.eventually (gt_mem_nhds hδ)).and (hC_E.eventually (gt_mem_nhds hδ))).exists
  set R : ℝ := (n₂ : ℝ) + 1
  have hR : 0 < R := by dsimp only [R]; positivity
  let u₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ energyRadialCutoff R x * u₁ x
  have hu₂_pair := mem_nonlocalEuclideanDirichletDomain_mul_lip hadm zero_le_one
    (lipschitzWith_energyRadialCutoff hR)
    (fun x ↦ by
      rw [abs_of_nonneg (energyRadialCutoff_nonneg R x)]
      exact energyRadialCutoff_le_one R x)
    hu₁_Lp hu₁_dom
  have hu₂_bdd : ∀ x, |u₂ x| ≤ (n₁ : ℝ) := fun x ↦ by
    dsimp only [u₂]
    rw [abs_mul, abs_of_nonneg (energyRadialCutoff_nonneg R x)]
    exact (mul_le_mul_of_nonneg_right (energyRadialCutoff_le_one R x) (abs_nonneg _)).trans
      (by simpa using abs_truncFun_le (Nat.cast_nonneg n₁) (u₀ x))
  have hu₂_zero : ∀ x, x ∉ D ∩ Metric.closedBall 0 (2 * R) → u₂ x = 0 := fun x hx ↦ by
    dsimp only [u₂, u₁]
    by_cases hxD : x ∈ D
    · have hnotB : x ∉ Metric.closedBall 0 (2 * R) := fun hB ↦ hx ⟨hxD, hB⟩
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnotB
      rw [energyRadialCutoff_eq_zero hR hnotB.le, zero_mul]
    · rw [hu₀_zero x hxD, truncFun_zero_right (Nat.cast_nonneg n₁), mul_zero]
  have hu₂_nn : (∀ x, 0 ≤ u₀ x) → ∀ x, 0 ≤ u₂ x := fun hnn x ↦ by
    refine mul_nonneg (energyRadialCutoff_nonneg R x) ?_
    dsimp only [u₁]
    rw [truncFun_def]
    exact le_max_of_le_right (le_min (Nat.cast_nonneg n₁) (hnn x))
  obtain ⟨v, K, hv_supp, hv_D, hv_lip, hv_nn, hv_L2, hv_E⟩ :=
    approx_bounded_compact_in_domain hadm hD hu₂_bdd hu₂_zero
      hu₂_pair.1 hu₂_pair.2 (Real.sqrt_pos.mpr hδ)
  rw [Real.sq_sqrt hδ.le] at hv_L2 hv_E
  refine ⟨v, K, hv_supp, hv_D, hv_lip, fun hnn ↦ hv_nn (hu₂_nn hnn), ?_, ?_⟩
  · have hv_Lp : MemLp v 2 volume :=
      (memLp_two_iff_integrable_sq hv_lip.continuous.aestronglyMeasurable).mpr
        ((hv_lip.continuous.pow 2).integrable_of_hasCompactSupport
          (hv_supp.comp_left (zero_pow two_ne_zero)))
    have hi1 : Integrable (fun x ↦ (v x - u₂ x) ^ 2) volume :=
      (hv_Lp.sub hu₂_pair.1).integrable_sq
    have hi2 : Integrable (fun x ↦ (u₂ x - u₁ x) ^ 2) volume :=
      (hu₂_pair.1.sub hu₁_Lp).integrable_sq
    have hi3 : Integrable (fun x ↦ (u₁ x - u₀ x) ^ 2) volume :=
      (hu₁_Lp.sub hu₀_Lp).integrable_sq
    have hi0 : Integrable (fun x ↦ (v x - u₀ x) ^ 2) volume :=
      (hv_Lp.sub hu₀_Lp).integrable_sq
    have hle : ∫ x, (v x - u₀ x) ^ 2 ≤
        4 * (∫ x, (v x - u₂ x) ^ 2) + 4 * (∫ x, (u₂ x - u₁ x) ^ 2) +
          4 * (∫ x, (u₁ x - u₀ x) ^ 2) := by
      have h12 : Integrable (fun x ↦ 4 * (v x - u₂ x) ^ 2 + 4 * (u₂ x - u₁ x) ^ 2) volume :=
        (hi1.const_mul 4).add (hi2.const_mul 4)
      have hpt : ∀ x, (v x - u₀ x) ^ 2 ≤
          (4 * (v x - u₂ x) ^ 2 + 4 * (u₂ x - u₁ x) ^ 2) + 4 * (u₁ x - u₀ x) ^ 2 := fun x ↦ by
        have h1 : v x - u₀ x = (v x - u₂ x) + (u₂ x - u₁ x) + (u₁ x - u₀ x) := by ring
        rw [h1]
        nlinarith [sq_nonneg ((v x - u₂ x) - (u₂ x - u₁ x)),
          sq_nonneg ((v x - u₂ x) - (u₁ x - u₀ x)),
          sq_nonneg ((u₂ x - u₁ x) - (u₁ x - u₀ x))]
      calc ∫ x, (v x - u₀ x) ^ 2
          ≤ ∫ x, ((4 * (v x - u₂ x) ^ 2 + 4 * (u₂ x - u₁ x) ^ 2) + 4 * (u₁ x - u₀ x) ^ 2) :=
            integral_mono hi0 (h12.add (hi3.const_mul 4)) hpt
        _ = 4 * (∫ x, (v x - u₂ x) ^ 2) + 4 * (∫ x, (u₂ x - u₁ x) ^ 2) +
              4 * (∫ x, (u₁ x - u₀ x) ^ 2) := by
            rw [integral_add h12 (hi3.const_mul 4),
              integral_add (hi1.const_mul 4) (hi2.const_mul 4),
              integral_const_mul, integral_const_mul, integral_const_mul]
    have hn₂_eq : ∫ x, (u₂ x - u₁ x) ^ 2 = ∫ x, ((energyRadialCutoff R x - 1) * u₁ x) ^ 2 :=
      integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only [u₂]; ring)
    have hδ_le : 12 * δ ≤ ε := by
      have hmax : (1 : ℝ) ≤ max L₃ 1 := le_max_right L₃ 1
      dsimp only [δ]
      have hpos_m : 0 < 16 * max L₃ 1 := by positivity
      rw [mul_div_assoc', div_le_iff₀ hpos_m]; nlinarith
    linarith [hn₁_L2, hn₂_L2, hv_L2, hn₂_eq]
  · have hv_dom := mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hadm Set.univ
      hv_supp hv_lip
    have hvu₀_dom := mem_nonlocalEuclideanDirichletDomain_sub hadm.hasTemperingProfile hκ
      hv_dom hu₀_dom
    have hE_le := (radialJumpEnergy_dirichletForm_bounds hadm.hasTemperingProfile hκ_inst
      hvu₀_dom).2
    have hvu₂ := mem_nonlocalEuclideanDirichletDomain_sub hadm.hasTemperingProfile hκ
      hv_dom hu₂_pair.2
    have hu₂u₁ := mem_nonlocalEuclideanDirichletDomain_sub hadm.hasTemperingProfile hκ
      hu₂_pair.2 hu₁_dom
    have hu₁u₀ := mem_nonlocalEuclideanDirichletDomain_sub hadm.hasTemperingProfile hκ
      hu₁_dom hu₀_dom
    have hstep1 : radialJumpEnergy β α ψ (fun x ↦ v x - u₀ x) ≤
        2 * radialJumpEnergy β α ψ (fun x ↦ v x - u₂ x) +
          2 * radialJumpEnergy β α ψ (fun x ↦ u₂ x - u₀ x) := by
      have heq : (fun x ↦ v x - u₀ x) = fun x ↦ (v x - u₂ x) + (u₂ x - u₀ x) := by ext x; ring
      rw [heq]
      exact radialJumpEnergy_add_le hadm hvu₂
        (mem_nonlocalEuclideanDirichletDomain_sub hadm.hasTemperingProfile hκ hu₂_pair.2 hu₀_dom)
    have hstep2 : radialJumpEnergy β α ψ (fun x ↦ u₂ x - u₀ x) ≤
        2 * radialJumpEnergy β α ψ (fun x ↦ u₂ x - u₁ x) +
          2 * radialJumpEnergy β α ψ (fun x ↦ u₁ x - u₀ x) := by
      have heq : (fun x ↦ u₂ x - u₀ x) = fun x ↦ (u₂ x - u₁ x) + (u₁ x - u₀ x) := by ext x; ring
      rw [heq]
      exact radialJumpEnergy_add_le hadm hu₂u₁ hu₁u₀
    have hn₂_eq : radialJumpEnergy β α ψ (fun x ↦ u₂ x - u₁ x) =
        radialJumpEnergy β α ψ (fun x ↦ (energyRadialCutoff R x - 1) * u₁ x) := by
      congr 1; ext x; dsimp only [u₂]; ring
    have hrad_lt : radialJumpEnergy β α ψ (fun x ↦ v x - u₀ x) < 10 * δ := by
      linarith [hv_E, hn₂_E, hn₁_E, hn₂_eq]
    have hL₃_mul : L₃ * (10 * δ) ≤ ε := by
      have hmax : L₃ ≤ max L₃ 1 := le_max_left L₃ 1
      dsimp only [δ]
      have hpos_m : 0 < 16 * max L₃ 1 := by positivity
      rw [show L₃ * (10 * (ε / (16 * max L₃ 1))) = (10 * L₃ * ε) / (16 * max L₃ 1) by ring,
        div_le_iff₀ hpos_m]; nlinarith
    exact hE_le.trans_lt ((mul_lt_mul_of_pos_left hrad_lt hL₃).trans_le hL₃_mul)

/-- `C_c^{Lip}(D)` density in `ℱ₀(D)` (preserving nonnegativity): for any open set `D` with
`HasLocalInwardTranslation D` and any `u ∈ L²(ℝᵈ) ∩ ℱ(ℝᵈ)` vanishing a.e. outside `D`, there
exists `v ∈ C_c^{Lip}(D)` approximating `u` within `ε` in `L²(ℝᵈ)` and in
`nonlocalEuclideanDirichletForm`, with `0 ≤ v` everywhere whenever `0 ≤ᵐ u`. -/
theorem exists_ccLip_approx_of_hasLocalInwardTranslation (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : HasLocalInwardTranslation D)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_Lp : MemLp u 2 volume)
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hu_zero : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, x ∉ D → u x = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (v : EuclideanSpace ℝ (Fin d) → ℝ) (K : ℝ≥0),
      HasCompactSupport v ∧ tsupport v ⊆ D ∧ LipschitzWith K v ∧
      (0 ≤ᵐ[volume] u → ∀ x, 0 ≤ v x) ∧
      ∫ x, (v x - u x) ^ 2 < ε ∧
      nonlocalEuclideanDirichletForm β α ψ κ Set.univ (fun x ↦ v x - u x) (fun x ↦ v x - u x) <
        ε := by
  have htrans : ∀ {u₀ : EuclideanSpace ℝ (Fin d) → ℝ},
      u₀ =ᵐ[volume] u → Measurable u₀ → (∀ x, x ∉ D → u₀ x = 0) →
      (0 ≤ᵐ[volume] u → ∀ x, 0 ≤ u₀ x) →
      ∃ (v : EuclideanSpace ℝ (Fin d) → ℝ) (K : ℝ≥0),
        HasCompactSupport v ∧ tsupport v ⊆ D ∧ LipschitzWith K v ∧
        (0 ≤ᵐ[volume] u → ∀ x, 0 ≤ v x) ∧
        ∫ x, (v x - u x) ^ 2 < ε ∧
        nonlocalEuclideanDirichletForm β α ψ κ Set.univ (fun x ↦ v x - u x) (fun x ↦ v x - u x) <
          ε := fun {u₀} hu₀_ae hu₀_meas hu₀_zero hu₀_nn ↦ by
    have hu₀_Lp : MemLp u₀ 2 volume := hu_Lp.ae_eq hu₀_ae.symm
    have hu₀_dom : u₀ ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ :=
      mem_nonlocalEuclideanDirichletDomain_congr_ae hu hu₀_meas hu₀_ae.symm
    obtain ⟨v, K, hv_supp, hv_D, hv_lip, hv_nn, hv_L2, hv_E⟩ :=
      approx_strictZero_in_domain hadm hD hu₀_Lp hu₀_dom hu₀_zero hε
    have hL2_eq : ∫ x, (v x - u x) ^ 2 = ∫ x, (v x - u₀ x) ^ 2 :=
      integral_congr_ae (hu₀_ae.mono fun x hx ↦ by dsimp only; rw [hx])
    have hv_dom := mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hadm Set.univ
      hv_supp hv_lip
    have hE_eq : nonlocalEuclideanDirichletForm β α ψ κ Set.univ (fun x ↦ v x - u x)
          (fun x ↦ v x - u x) =
        nonlocalEuclideanDirichletForm β α ψ κ Set.univ (fun x ↦ v x - u₀ x)
          (fun x ↦ v x - u₀ x) := by
      have h1 := mem_nonlocalEuclideanDirichletDomain_sub hadm.hasTemperingProfile
        hadm.hasEllipticHolderJumpCoeff hv_dom hu
      have h2 := mem_nonlocalEuclideanDirichletDomain_sub hadm.hasTemperingProfile
        hadm.hasEllipticHolderJumpCoeff hv_dom hu₀_dom
      rw [nonlocalEuclideanDirichletForm_self_eq_integral_prod h1,
        nonlocalEuclideanDirichletForm_self_eq_integral_prod h2,
        Set.univ_prod_univ, Measure.restrict_univ]
      refine integral_congr_ae ?_
      have hae1 := (Measure.quasiMeasurePreserving_fst
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))).ae hu₀_ae
      have hae2 := (Measure.quasiMeasurePreserving_snd
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))).ae hu₀_ae
      filter_upwards [hae1, hae2] with q hq1 hq2
      rw [hq1, hq2]
    exact ⟨v, K, hv_supp, hv_D, hv_lip, fun h ↦ hv_nn (hu₀_nn h), by rwa [hL2_eq], by rwa [hE_eq]⟩
  by_cases hnn : 0 ≤ᵐ[volume] u
  · refine htrans (u₀ := D.indicator (fun x ↦ max (u x) 0)) ?_
      ((hu.1.max measurable_const).indicator hD.isOpen.measurableSet)
      (fun x hx ↦ Set.indicator_of_notMem hx _)
      (fun _ x ↦ Set.indicator_nonneg (fun _ _ ↦ le_max_right _ _) x)
    filter_upwards [hu_zero, hnn] with x hx0 hxnn
    have hxnn' : 0 ≤ u x := hxnn
    by_cases hxD : x ∈ D
    · simp [hxD, max_eq_left hxnn']
    · simp [hxD, hx0 hxD]
  · refine htrans (u₀ := D.indicator u) ?_ (hu.1.indicator hD.isOpen.measurableSet)
      (fun x hx ↦ Set.indicator_of_notMem hx _) (fun h ↦ absurd h hnn)
    filter_upwards [hu_zero] with x hx0
    by_cases hxD : x ∈ D
    · simp [hxD]
    · simp [hxD, hx0 hxD]

end DomainCcLipDensity

end ProbabilityTheory
