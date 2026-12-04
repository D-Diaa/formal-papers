module

public import PaperLib.Analysis.PDE.StableSemilinear.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
import PaperLib.Analysis.PDE.StableSemilinear.SternbergZumbrun
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Higher Integrability and $L^2$-to-$L^1$ Gradient Bounds for Stable Solutions

Formalizes: Simon's covering iteration lemma,
the interior $W^{1,1}$ estimate for `‖∇ u‖²`, higher integrability of `∇ u` in `L^{2n/(n-1)}`,
and the scale-invariant $L^2$-to-$L^1$ gradient bound for classical stable solutions.

## Main declarations

- `simon_covering_lemma` (`\label{lem:stable-semilinear-simon-lemma}`)
- `exists_setIntegral_norm_fderiv_norm_sq_le` (`\label{lem:stable-semilinear-w11-grad-sq}`)
- `exists_higher_integrability_gradient_ball`
  (`\label{prop:stable-semilinear-higher-integrability}`)
- `exists_l2_le_l1_gradient_ball_of_isClassicalStableSolution`
  (`\label{thm:stable-semilinear-l2-to-l1}`)
- `gradientBounds_witness_neg_norm_sq`
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Gradient NNReal Topology

/-! ### Section 1: Simon's Abstract Covering Iteration Lemma -/

section SimonCovering

private theorem ball_subset_ball_radius_le {n : ℕ} (hn : 1 ≤ n) {y : EuclideanSpace ℝ (Fin n)}
    {ρ : ℝ} (hsub : ball y ρ ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) 1) : ρ ≤ 1 := by
  by_contra! hρ; let e := EuclideanSpace.basisFun (Fin n) ℝ ⟨0, hn⟩
  have he : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.norm_eq_one ⟨0, hn⟩
  let v := (if 0 ≤ ⟪y, e⟫_ℝ then (1 : ℝ) else -1) • e
  have hv : ‖v‖ = 1 := by
    dsimp only [v]; split_ifs <;> simp only [norm_smul, norm_one, norm_neg, he, mul_one]
  have hyv : 0 ≤ ⟪y, v⟫_ℝ := by
    dsimp only [v]; split_ifs with h
    · rwa [inner_smul_right, one_mul]
    · rw [inner_smul_right, neg_one_mul, neg_nonneg]; exact (not_le.1 h).le
  have hx1 : ‖y + v‖ < 1 := mem_ball_zero_iff.1 <| hsub <| by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hv]; exact hρ
  nlinarith [norm_add_sq_real y v, sq_nonneg ‖y‖, sq_lt_sq' (by linarith [norm_nonneg (y + v)]) hx1]

private theorem exists_finite_ball_cover_half {n : ℕ} :
    ∃ (N : ℕ) (c : Fin N → EuclideanSpace ℝ (Fin n)), 1 ≤ N ∧
      (∀ j, c j ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)) ∧
      closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ⊆ ⋃ j, ball (c j) (1 / 8) := by
  have hcov : closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ⊆
      ⋃ c ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), ball c (1 / 8) := fun x hx ↦ by
    rw [mem_closedBall_zero_iff] at hx; refine mem_iUnion₂.2 ⟨(7 / 8 : ℝ) • x, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
    · rw [mem_ball, dist_eq_norm, show x - (7 / 8 : ℝ) • x = (1 / 8 : ℝ) • x by module,
        norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
  obtain ⟨_, ht_sub, ht_fin, htcov⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)).elim_finite_subcover_image
      (fun _ _ ↦ isOpen_ball) hcov
  have htf_ne : ht_fin.toFinset.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    obtain ⟨c, hct, _⟩ := mem_iUnion₂.1
      (htcov (mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / 2)))
    exact Finset.notMem_empty c (h ▸ ht_fin.mem_toFinset.2 hct)
  let e := (Fintype.equivFin ht_fin.toFinset).symm
  refine ⟨Fintype.card ht_fin.toFinset, fun j ↦ (e j).1, Fintype.card_coe _ ▸ htf_ne.card_pos,
    fun j ↦ ht_sub (ht_fin.mem_toFinset.1 (e j).2), fun x hx ↦ ?_⟩
  obtain ⟨c, hct, hxc⟩ := mem_iUnion₂.1 (htcov hx)
  exact mem_iUnion.2 ⟨e.symm ⟨c, ht_fin.mem_toFinset.2 hct⟩, by simpa using hxc⟩

/-- **Simon's abstract covering iteration lemma** on open subballs of `ball 0 1` in `ℝⁿ`:
if `S` is nonnegative, monotone, and finitely subadditive on open subballs of `ball 0 1`, and
satisfies `ρ ^ β * S (ball y (ρ / 2)) ≤ ε * ρ ^ β * S (ball y ρ) + M` on every subball
`ball y ρ ⊆ ball 0 1` (`0 < ρ`) for `0 ≤ ε ≤ ε₀`, then `S (ball 0 (1 / 2)) ≤ C * M`. -/
theorem simon_covering_lemma {n : ℕ} {β : ℝ} (hβ : 0 ≤ β) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ (S : Set (EuclideanSpace ℝ (Fin n)) → ℝ),
        (∀ y : EuclideanSpace ℝ (Fin n), ∀ ρ : ℝ, 0 < ρ →
          ball y ρ ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) 1 → 0 ≤ S (ball y ρ)) →
        (∀ y₁ y₂ : EuclideanSpace ℝ (Fin n), ∀ ρ₁ ρ₂ : ℝ, 0 < ρ₁ → 0 < ρ₂ →
          ball y₁ ρ₁ ⊆ ball y₂ ρ₂ → ball y₂ ρ₂ ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) 1 →
          S (ball y₁ ρ₁) ≤ S (ball y₂ ρ₂)) →
        (∀ (m : ℕ) (y : EuclideanSpace ℝ (Fin n)) (ρ : ℝ)
          (ys : Fin m → EuclideanSpace ℝ (Fin n)) (ρs : Fin m → ℝ),
          0 < ρ → ball y ρ ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) 1 → (∀ i, 0 < ρs i) →
          (∀ i, ball (ys i) (ρs i) ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) 1) →
          ball y ρ ⊆ ⋃ i, ball (ys i) (ρs i) → S (ball y ρ) ≤ ∑ i, S (ball (ys i) (ρs i))) →
        ∀ {ε M : ℝ}, 0 ≤ ε → ε ≤ ε₀ → 0 ≤ M →
          (∀ y : EuclideanSpace ℝ (Fin n), ∀ ρ : ℝ, 0 < ρ →
            ball y ρ ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) 1 →
            ρ ^ β * S (ball y (ρ / 2)) ≤ ε * ρ ^ β * S (ball y ρ) + M) →
          S (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)) ≤ C * M := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨N, c, hN, hc_mem, hc_cov⟩ := exists_finite_ball_cover_half (n := n)
  let ε₀ : ℝ := (2 * (N : ℝ) * (2 : ℝ) ^ β)⁻¹; let C : ℝ := max 2 (2 * (N : ℝ) * (4 : ℝ) ^ β)
  refine ⟨ε₀, by positivity, C, by positivity, fun S hnonneg hmono hsubadd ε M _ hε hM hstep ↦ ?_⟩
  by_cases hn0 : n = 0
  · subst hn0
    have hball_eq : ball (0 : E) (1 / 2) = ball (0 : E) 1 := by ext x; simp [Subsingleton.elim x 0]
    have h01 := hstep 0 1 zero_lt_one subset_rfl
    rw [Real.one_rpow, one_mul, mul_one, ← hball_eq] at h01
    have h1 : (1 : ℝ) ≤ (N : ℝ) * (2 : ℝ) ^ β :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast hN) (Real.one_le_rpow (by norm_num) hβ)
    have hε_half : ε ≤ 1 / 2 := hε.trans (by
      dsimp only [ε₀]; rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left zero_le_one
        (by positivity) (by linarith))
    have hS0 := hnonneg 0 (1 / 2) (by norm_num) (ball_subset_ball (by norm_num))
    exact (show S (ball 0 (1 / 2)) ≤ 2 * M by nlinarith).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hM)
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn0
  let A : Set ℝ := {q : ℝ | ∃ (z : E) (r : ℝ),
    0 < r ∧ ball z r ⊆ ball (0 : E) 1 ∧ q = r ^ β * S (ball z (r / 2))}
  have hA_ne : A.Nonempty := ⟨S (ball 0 (1 / 2)), 0, 1, zero_lt_one, subset_rfl, by simp⟩
  have hA_bdd : BddAbove A := ⟨S (ball 0 1), by
    rintro q ⟨z, r, hr, hzr, rfl⟩
    have hsub : ball z (r / 2) ⊆ ball (0 : E) 1 := (ball_subset_ball (half_le_self hr.le)).trans hzr
    exact (mul_le_mul_of_nonneg_right (Real.rpow_le_one hr.le
        (ball_subset_ball_radius_le hn hzr) hβ) (hnonneg z (r / 2) (half_pos hr) hsub)).trans
      (by simpa only [one_mul] using (one_mul (S (ball 0 1))).symm ▸
        hmono z 0 (r / 2) 1 (half_pos hr) zero_lt_one hsub subset_rfl)⟩
  let Q : ℝ := sSup A
  have hQ_nn : 0 ≤ Q := (hnonneg 0 (1 / 2) (by norm_num) (ball_subset_ball (by norm_num))).trans
    (le_csSup hA_bdd ⟨0, 1, zero_lt_one, subset_rfl, by simp⟩)
  have hQ_step : ∀ (z : E) (r : ℝ), 0 < r → ball z r ⊆ ball (0 : E) 1 →
      r ^ β * S (ball z (r / 2)) ≤ (N : ℝ) * (2 : ℝ) ^ β * ε * Q + (N : ℝ) * (4 : ℝ) ^ β * M := by
    intro z r hr hzr; let zs : Fin N → E := fun j ↦ z + r • c j
    have hzs_half : ∀ j, ball (zs j) (r / 2) ⊆ ball z r := fun j x hx ↦ by
      rw [mem_ball, dist_eq_norm, show x - z = (x - zs j) + r • c j by dsimp only [zs]; abel]
      rw [mem_ball, dist_eq_norm] at hx
      have hc := mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 (hc_mem j)) hr
      refine (norm_add_le _ _).trans_lt ?_; rw [norm_smul, Real.norm_of_nonneg hr.le]; linarith
    have hzs_qtr : ∀ j, ball (zs j) (r / 4) ⊆ ball (0 : E) 1 := fun j ↦
      ((ball_subset_ball (by linarith)).trans (hzs_half j)).trans hzr
    have hcov_r : ball z (r / 2) ⊆ ⋃ j, ball (zs j) (r / 8) := fun x hx ↦ by
      have hx' : r⁻¹ • (x - z) ∈ closedBall (0 : E) (1 / 2) := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le),
          inv_mul_le_iff₀ hr]
        linarith [show ‖x - z‖ < r / 2 by simpa [mem_ball, dist_eq_norm] using hx]
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hc_cov hx'); refine mem_iUnion.2 ⟨j, ?_⟩
      rw [mem_ball, dist_eq_norm] at hj ⊢
      rw [show x - zs j = r • (r⁻¹ • (x - z) - c j) by
        dsimp only [zs]; rw [smul_sub, smul_inv_smul₀ hr.ne']; abel,
        norm_smul, Real.norm_of_nonneg hr.le]
      exact (mul_lt_mul_of_pos_left hj hr).trans_eq (by ring)
    have hsub := hsubadd N z (r / 2) zs (fun _ ↦ r / 8) (half_pos hr)
      ((ball_subset_ball (half_le_self hr.le)).trans hzr) (fun _ ↦ by positivity)
      (fun j ↦ (ball_subset_ball (by linarith)).trans (hzs_qtr j)) hcov_r
    have hterm : ∀ j : Fin N,
        r ^ β * S (ball (zs j) (r / 8)) ≤ (2 : ℝ) ^ β * ε * Q + (4 : ℝ) ^ β * M := fun j ↦ by
      have hq := hstep (zs j) (r / 4) (by positivity) (hzs_qtr j)
      rw [show (r / 4) / 2 = r / 8 by ring] at hq
      have hr2_pos : 0 < (r / 2) ^ β := Real.rpow_pos_of_pos (by positivity) β
      have hS_q : S (ball (zs j) (r / 4)) ≤ (r / 2) ^ (-β) * Q := by
        rw [Real.rpow_neg (by positivity), inv_mul_eq_div, le_div_iff₀ hr2_pos]
        exact (le_csSup hA_bdd ⟨zs j, r / 2, half_pos hr, (hzs_half j).trans hzr,
          by ring_nf⟩).trans_eq' (mul_comm _ _)
      have h4_eq : r ^ β = (4 : ℝ) ^ β * (r / 4) ^ β := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; ring
      have h2_eq : r ^ β * (r / 2) ^ (-β) = (2 : ℝ) ^ β := by
        rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, div_eq_iff hr2_pos.ne',
          ← Real.mul_rpow (by positivity) (by positivity)]; congr 1; ring
      calc r ^ β * S (ball (zs j) (r / 8))
          = (4 : ℝ) ^ β * ((r / 4) ^ β * S (ball (zs j) (r / 8))) := by rw [h4_eq, mul_assoc]
        _ ≤ (4 : ℝ) ^ β * (ε * (r / 4) ^ β * S (ball (zs j) (r / 4)) + M) := by gcongr
        _ = ε * (r ^ β * S (ball (zs j) (r / 4))) + (4 : ℝ) ^ β * M := by rw [mul_add, h4_eq]; ring
        _ ≤ ε * (r ^ β * ((r / 2) ^ (-β) * Q)) + (4 : ℝ) ^ β * M := by gcongr
        _ = (2 : ℝ) ^ β * ε * Q + (4 : ℝ) ^ β * M := by rw [← mul_assoc (r ^ β), h2_eq]; ring
    calc r ^ β * S (ball z (r / 2)) ≤ r ^ β * ∑ j : Fin N, S (ball (zs j) (r / 8)) := by gcongr
      _ = ∑ j : Fin N, r ^ β * S (ball (zs j) (r / 8)) := Finset.mul_sum _ _ _
      _ ≤ ∑ _j : Fin N, ((2 : ℝ) ^ β * ε * Q + (4 : ℝ) ^ β * M) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (N : ℝ) * (2 : ℝ) ^ β * ε * Q + (N : ℝ) * (4 : ℝ) ^ β * M := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hQ_le := csSup_le hA_ne fun q ⟨z, r, hr, hzr, hq⟩ ↦ hq ▸ hQ_step z r hr hzr
  have hε_half : (N : ℝ) * (2 : ℝ) ^ β * ε ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hε (by positivity)).trans_eq (by dsimp only [ε₀]; field_simp)
  have hQ_final : Q ≤ 2 * (N : ℝ) * (4 : ℝ) ^ β * M := by
    linarith [mul_le_mul_of_nonneg_right hε_half hQ_nn]
  exact (le_csSup hA_bdd ⟨0, 1, zero_lt_one, subset_rfl, by simp⟩).trans
    (hQ_final.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hM))

end SimonCovering

/-! ### Section 2: Interior $W^{1,1}$ Estimate for `‖∇ u‖²` -/

private theorem contDiffOn_grad {n : ℕ} {B : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 2 u B) :
    ContDiffOn ℝ 1 (∇ u) B := fun _ hx ↦
  ((hu.contDiffAt (B.isOpen.mem_nhds hx)).gradient_right (m := 1) le_rfl).contDiffWithinAt

section W11GradSq

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

private theorem inner_basisFun_right (v : E) (i : Fin n) :
    ⟪v, EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ = v i := by
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]

private theorem gradient_mul_apply {g h : E → ℝ} {x : E}
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) :
    ∇ (fun y ↦ g y * h y) x = h x • ∇ g x + g x • ∇ h x := by
  apply (toDual ℝ _).injective; ext v
  simp only [toDual_gradient, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    fderiv_fun_mul hg hh]; ring

private theorem hessian_symm {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) (v w : E) :
    ⟪fderiv ℝ (∇ u) x v, w⟫_ℝ = ⟪v, fderiv ℝ (∇ u) x w⟫_ℝ :=
  isSymmetric_of_hasFDerivAt_gradient
    ((hu.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by norm_num))
    ((hu.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt v w

private theorem gradient_half_norm_sq_gradient {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) :
    ∇ (fun y ↦ ‖∇ u y‖ ^ 2 / 2) x = fderiv ℝ (∇ u) x (∇ u x) := by
  have hgrad := (hu.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hfd : HasFDerivAt (fun y ↦ ‖∇ u y‖ ^ 2 / 2)
      ((innerSL ℝ (∇ u x)).comp (fderiv ℝ (∇ u) x)) x := by
    refine (((hgrad.hasFDerivAt.norm_sq).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by ring)).congr_fderiv ?_
    ext v; simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  apply (toDual ℝ _).injective; ext v
  rw [toDual_gradient, hfd.fderiv, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    toDual_apply_apply, hessian_symm hu (∇ u x) v]

private theorem hasFDerivAt_gradient_coord {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x)
    (i : Fin n) :
    HasFDerivAt (fun y ↦ ∇ u y i) ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (∇ u) x)) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
    ((hu.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt

private theorem laplacian_eq_sum_hessian_diag {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) :
    Δ u x = ∑ i : Fin n, fderiv ℝ (∇ u) x (EuclideanSpace.basisFun (Fin n) ℝ i) i := by
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [laplacian_eq_sum_fderiv_fderiv_apply b ((hu.fderiv_right (m := 1) le_rfl).differentiableAt
    one_ne_zero)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heq : (fun y ↦ fderiv ℝ u y (b i)) = fun y ↦ ∇ u y i := by
    funext y; rw [← inner_gradient_left, inner_basisFun_right]
  rw [heq, (hasFDerivAt_gradient_coord hu i).fderiv]; rfl

private theorem sum_norm_sq_orthonormalBasis_eq {H : E →L[ℝ] E}
    (b₁ b₂ : OrthonormalBasis (Fin n) ℝ E) :
    ∑ i : Fin n, ‖H (b₁ i)‖ ^ 2 = ∑ j : Fin n, ‖H (b₂ j)‖ ^ 2 := by
  let Hstar := ContinuousLinearMap.adjoint H
  have haux : ∀ b : OrthonormalBasis (Fin n) ℝ E,
      ∑ i : Fin n, ‖H (b i)‖ ^ 2 = ∑ k : Fin n, ‖Hstar (b₂ k)‖ ^ 2 := fun b ↦ by
    simp_rw [← b₂.sum_sq_inner_left (H (b _))]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← b.sum_sq_inner_left (Hstar (b₂ k))]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← ContinuousLinearMap.adjoint_inner_right H (b i) (b₂ k), real_inner_comm]
  rw [haux b₁, haux b₂]

private theorem exists_orthonormalBasis_with_unit {e : E} (he : ‖e‖ = 1) :
    ∃ (b : OrthonormalBasis (Fin n) ℝ E) (i₀ : Fin n), b i₀ = e := by
  have hpos : 0 < n := by
    by_contra h0; have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hn0; simp [Subsingleton.elim e 0] at he
  let i₀ : Fin n := ⟨0, hpos⟩
  have horth : Orthonormal ℝ (({i₀} : Set (Fin n)).domRestrict fun _ ↦ e) := by
    rw [orthonormal_iff_ite]; intro x y
    have hxy : x = y := Subtype.ext ((mem_singleton_iff.1 x.2).trans (mem_singleton_iff.1 y.2).symm)
    subst hxy; simp [he]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
  exact ⟨b, i₀, hb i₀ (mem_singleton i₀)⟩

private theorem abs_tangentialLaplacian_le {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) :
    |tangentialLaplacian u x| ≤ Real.sqrt n * Real.sqrt (geometricCurvatureSq u x) := by
  rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, ← Real.sqrt_mul (Nat.cast_nonneg n)]
  exact Real.sqrt_le_sqrt (tangentialLaplacian_sq_le_dim_mul hu)

private theorem hessian_radial_identities {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) :
    ⟪fderiv ℝ (∇ u) x (∇ u x), ∇ u x⟫_ℝ = ‖∇ u x‖ ^ 2 * (Δ u x - tangentialLaplacian u x) ∧
      ‖fderiv ℝ (∇ u) x (∇ u x)‖ ^ 2 ≤
        ‖∇ u x‖ ^ 2 * ((Δ u x - tangentialLaplacian u x) ^ 2 + geometricCurvatureSq u x) := by
  by_cases hg : ∇ u x = 0; · simp [hg]
  have hgn : 0 < ‖∇ u x‖ := norm_pos_iff.2 hg
  have hinner : ⟪fderiv ℝ (∇ u) x (∇ u x), ∇ u x⟫_ℝ =
      ‖∇ u x‖ ^ 2 * (Δ u x - tangentialLaplacian u x) := by
    rw [tangentialLaplacian_def]; simp only [hg, ↓reduceIte, gradient_half_norm_sq_gradient hu]
    field_simp [hgn.ne']; ring
  refine ⟨hinner, ?_⟩
  obtain ⟨b, i₀, hbi₀⟩ := exists_orthonormalBasis_with_unit
    (e := ‖∇ u x‖⁻¹ • ∇ u x) (by simp [norm_smul, inv_mul_cancel₀ hgn.ne'])
  set H := fderiv ℝ (∇ u) x
  have hFrob : hessianFrobSq u x = ∑ i : Fin n, ‖H (b i)‖ ^ 2 := by
    rw [hessianFrobSq_def, Finset.sum_congr rfl fun i _ ↦ by
      have hc : ∇ (fun y ↦ ∇ u y i) x = H (EuclideanSpace.basisFun (Fin n) ℝ i) := by
        apply (toDual ℝ _).injective; ext v
        rw [toDual_gradient, (hasFDerivAt_gradient_coord hu i).fderiv]
        simp only [ContinuousLinearMap.comp_apply, toDual_apply_apply]
        change (H v) i = _; rw [← inner_basisFun_right, hessian_symm hu v, real_inner_comm]
      rw [hc]]
    exact sum_norm_sq_orthonormalBasis_eq (EuclideanSpace.basisFun (Fin n) ℝ) b
  have hHu : H (∇ u x) = ‖∇ u x‖ • H (b i₀) := by
    rw [hbi₀, map_smul, smul_smul, mul_inv_cancel₀ hgn.ne', one_smul]
  have hnorm_sq : ‖H (∇ u x)‖ ^ 2 / ‖∇ u x‖ ^ 2 = ‖H (b i₀)‖ ^ 2 := by
    rw [hHu, norm_smul, Real.norm_of_nonneg hgn.le, mul_pow]; field_simp [hgn.ne']
  have hG : geometricCurvatureSq u x = ∑ i ∈ Finset.univ.erase i₀, ‖H (b i)‖ ^ 2 := by
    rw [geometricCurvatureSq_def]; simp only [hg, ↓reduceIte, gradient_half_norm_sq_gradient hu]
    rw [hFrob, hnorm_sq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), add_sub_cancel_left]
  have hH_diag : ⟪H (b i₀), b i₀⟫_ℝ = Δ u x - tangentialLaplacian u x := by
    rw [hbi₀, map_smul, inner_smul_left, inner_smul_right, conj_trivial, hinner]
    field_simp [hgn.ne']
  have hH_sq : ‖H (b i₀)‖ ^ 2 =
      ⟪H (b i₀), b i₀⟫_ℝ ^ 2 + ∑ i ∈ Finset.univ.erase i₀, ⟪H (b i₀), b i⟫_ℝ ^ 2 := by
    rw [← b.sum_sq_inner_left (H (b i₀)), ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hoff_le : ∑ i ∈ Finset.univ.erase i₀, ⟪H (b i₀), b i⟫_ℝ ^ 2 ≤ geometricCurvatureSq u x := by
    rw [hG]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hessian_symm hu (b i₀) (b i), real_inner_comm, ← sq_abs, ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (by simpa only [b.orthonormal.norm_eq_one i₀, mul_one] using
        norm_inner_le_norm (H (b i)) (b i₀)) 2
  calc ‖H (∇ u x)‖ ^ 2 = ‖∇ u x‖ ^ 2 * ‖H (b i₀)‖ ^ 2 := by
        rw [hHu, norm_smul, Real.norm_of_nonneg hgn.le, mul_pow]
    _ ≤ ‖∇ u x‖ ^ 2 * ((Δ u x - tangentialLaplacian u x) ^ 2 + geometricCurvatureSq u x) := by
        rw [hH_sq, hH_diag]; exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

private theorem norm_fderiv_grad_norm_sq_le {u : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (hΔ : Δ u x ≤ 0) :
    ‖fderiv ℝ (fun y ↦ ‖∇ u y‖ ^ 2) x‖ ≤ 2 * (‖∇ u x‖ * (-Δ u x)) +
      2 * (1 + Real.sqrt n) * (‖∇ u x‖ * Real.sqrt (geometricCurvatureSq u x)) := by
  rw [← norm_gradient_eq_norm_fderiv, show (fun y ↦ ‖∇ u y‖ ^ 2) =
      (2 : ℝ) • fun y ↦ ‖∇ u y‖ ^ 2 / 2 by funext y; simp only [Pi.smul_apply, smul_eq_mul]; ring,
    gradient_const_smul, conj_trivial, gradient_half_norm_sq_gradient hu, norm_smul,
    Real.norm_of_nonneg (by norm_num)]
  obtain ⟨-, hsq⟩ := hessian_radial_identities hu
  have hT_le := abs_tangentialLaplacian_le hu
  have hmid : (Δ u x - tangentialLaplacian u x) ^ 2 + geometricCurvatureSq u x ≤
      (|Δ u x - tangentialLaplacian u x| + Real.sqrt (geometricCurvatureSq u x)) ^ 2 := by
    rw [add_sq, sq_abs, Real.sq_sqrt (geometricCurvatureSq_nonneg hu)]
    linarith [mul_nonneg (mul_nonneg zero_le_two (abs_nonneg (Δ u x - tangentialLaplacian u x)))
      (Real.sqrt_nonneg (geometricCurvatureSq u x))]
  have hH_le : ‖fderiv ℝ (∇ u) x (∇ u x)‖ ≤
      ‖∇ u x‖ * (|Δ u x - tangentialLaplacian u x| + Real.sqrt (geometricCurvatureSq u x)) :=
    le_of_sq_le_sq ((hsq.trans (mul_le_mul_of_nonneg_left hmid (sq_nonneg _))).trans_eq
      (mul_pow _ _ _).symm) (by positivity)
  have hdiff_le : |Δ u x - tangentialLaplacian u x| ≤ -Δ u x + |tangentialLaplacian u x| :=
    (abs_sub _ _).trans_eq (by rw [abs_of_nonpos hΔ])
  calc 2 * ‖fderiv ℝ (∇ u) x (∇ u x)‖
      ≤ 2 * (‖∇ u x‖ * (|Δ u x - tangentialLaplacian u x| +
          Real.sqrt (geometricCurvatureSq u x))) := by gcongr
    _ ≤ 2 * (‖∇ u x‖ * ((-Δ u x + Real.sqrt n * Real.sqrt (geometricCurvatureSq u x)) +
          Real.sqrt (geometricCurvatureSq u x))) := by gcongr; linarith
    _ = 2 * (‖∇ u x‖ * (-Δ u x)) +
          2 * (1 + Real.sqrt n) * (‖∇ u x‖ * Real.sqrt (geometricCurvatureSq u x)) := by ring

private theorem integrableOn_compact_support_bound {Ω K : Set E}
    (hK : IsCompact K) (hΩ : MeasurableSet Ω) {g : E → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict Ω))
    {M : ℝ} (hbd : ∀ x ∈ K, |g x| ≤ M) (hzero : ∀ x ∉ K, g x = 0) :
    IntegrableOn g Ω volume := by
  refine (((integrable_indicator_iff hK.measurableSet).2
    (integrableOn_const hK.measure_lt_top.ne)).integrableOn).mono' hg
    ((ae_restrict_iff' hΩ).2 (ae_of_all _ fun x _ ↦ ?_))
  by_cases hxK : x ∈ K
  · rw [indicator_of_mem hxK, Real.norm_eq_abs]; exact hbd x hxK
  · rw [indicator_of_notMem hxK, hzero x hxK, norm_zero]

private theorem integrableOn_of_continuousOn_zero_outside {Ω : Opens E} {K : Set E}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) {g : E → ℝ} (hg : ContinuousOn g Ω)
    (hzero : ∀ x ∉ K, g x = 0) : IntegrableOn g Ω volume := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hg.mono hKΩ)
  exact integrableOn_compact_support_bound hK Ω.isOpen.measurableSet
    (hg.aestronglyMeasurable Ω.isOpen.measurableSet)
    (fun x hx ↦ by rw [← Real.norm_eq_abs]; exact hM x hx) hzero

private theorem aestronglyMeasurable_tangentialLaplacian {Ω : Opens E} {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) :
    AEStronglyMeasurable (tangentialLaplacian u) (volume.restrict (Ω : Set _)) := by
  rw [show tangentialLaplacian u = fun x ↦ Δ u x - ({y | ∇ u y ≠ 0}).indicator
      (fun y ↦ ⟪∇ (fun z ↦ ‖∇ u z‖ ^ 2 / 2) y, ∇ u y⟫_ℝ / ‖∇ u y‖ ^ 2) x from
    funext fun x ↦ by by_cases hg : ∇ u x = 0 <;> simp [tangentialLaplacian_def, hg]]
  exact ((hu.continuousOn_laplacian Ω.isOpen).aestronglyMeasurable Ω.isOpen.measurableSet).sub
    ((((continuous_inner.measurable.comp
      ((measurable_gradient _).prodMk (measurable_gradient u))).div
      ((measurable_gradient u).norm.pow_const 2)).indicator
      ((measurable_gradient u) (measurableSet_singleton 0)).compl).aestronglyMeasurable)

private theorem measurable_geometricCurvatureSq {u : E → ℝ} :
    Measurable (geometricCurvatureSq u) := by
  rw [show geometricCurvatureSq u = fun x ↦ hessianFrobSq u x - ({y | ∇ u y ≠ 0}).indicator
      (fun y ↦ ‖∇ (fun z ↦ ‖∇ u z‖ ^ 2 / 2) y‖ ^ 2 / ‖∇ u y‖ ^ 2) x from
    funext fun x ↦ by by_cases hg : ∇ u x = 0 <;> simp [geometricCurvatureSq_def, hg]]
  have hF : Measurable (hessianFrobSq u) := by
    rw [show hessianFrobSq u = fun x ↦ ∑ i : Fin n, ‖∇ (fun y ↦ ∇ u y i) x‖ ^ 2 from
      funext (hessianFrobSq_def u)]
    exact Finset.measurable_sum _ fun i _ ↦ (measurable_gradient _).norm.pow_const 2
  exact hF.sub (Measurable.indicator
    (((measurable_gradient _).norm.pow_const 2).div ((measurable_gradient u).norm.pow_const 2))
    ((measurable_gradient u) (measurableSet_singleton 0)).compl)

private theorem contDiffOn_sqrt_grad_sq_add {B : Opens E} {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u B) {ε : ℝ} (hε : 0 < ε) :
    ContDiffOn ℝ 1 (fun x ↦ Real.sqrt (‖∇ u x‖ ^ 2 + ε ^ 2)) B := fun _ hx ↦
  ((((contDiffOn_grad hu).contDiffAt (B.isOpen.mem_nhds hx)).norm_sq ℝ).add
    contDiffAt_const).sqrt (by positivity) |>.contDiffWithinAt

private theorem regularized_div_zero {B : Opens E} {u η : E → ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u B) (hη1 : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ (B : Set _)) {ε : ℝ} (hε : 0 < ε) :
    let rε : E → ℝ := fun x ↦ Real.sqrt (‖∇ u x‖ ^ 2 + ε ^ 2)
    ∫ x in (B : Set _), (2 * η x * rε x * ⟪∇ η x, ∇ u x⟫_ℝ -
        η x ^ 2 * (‖∇ u x‖ ^ 2 / rε x) * tangentialLaplacian u x -
        η x ^ 2 * (rε x + ‖∇ u x‖ ^ 2 / rε x) * (-Δ u x)) = 0 := by
  intro rε
  have hrε_pos : ∀ x, 0 < rε x := fun _ ↦ Real.sqrt_pos.2 (by positivity)
  have hgu_c1 := contDiffOn_grad hu_c2; have hrε_c1 := contDiffOn_sqrt_grad_sq_add hu_c2 hε
  have hη2_supp := tsupport_comp_subset (g := fun t : ℝ ↦ t ^ 2) (by norm_num) η
  let φ : E → ℝ := fun x ↦ η x ^ 2 * rε x
  have hφ_c1 : ContDiff ℝ 1 φ := by
    simpa only [φ, smul_eq_mul, mul_comm] using
      hrε_c1.contDiff_smul_of_tsupport_subset B.isOpen (hη1.pow 2).contDiffOn (hη2_supp.trans hηs)
  have hφ_supp : HasCompactSupport φ := (hηc.comp_left (zero_pow two_ne_zero)).mul_right
  have hφ_sub : tsupport φ ⊆ (B : Set _) := tsupport_mul_subset_left.trans (hη2_supp.trans hηs)
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  have hWi_int : ∀ i : Fin n,
      IntegrableOn (fun y ↦ fderiv ℝ (fun z ↦ φ z * ∇ u z i) y (b i)) (B : Set _) volume ∧
      ∫ x in (B : Set _), fderiv ℝ (fun y ↦ φ y * ∇ u y i) x (b i) = 0 := fun i ↦ by
    have hui : ContDiffOn ℝ 1 (fun y ↦ ∇ u y i) B :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn.comp hgu_c1 (mapsTo_univ _ _)
    have hWi_c1 : ContDiff ℝ 1 (fun y ↦ φ y * ∇ u y i) := by
      simpa only [smul_eq_mul, mul_comm] using
        hui.contDiff_smul_of_tsupport_subset B.isOpen hφ_c1.contDiffOn hφ_sub
    refine ⟨(TauCeti.integrable_fderiv_apply_of_hasCompactSupport
      hWi_c1 hφ_supp.mul_right (b i)).integrableOn, ?_⟩
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [fderiv_of_notMem_tsupport ℝ fun h ↦ hx ((tsupport_mul_subset_left.trans hφ_sub) h),
        zero_apply]]
    exact TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hWi_c1 hφ_supp.mul_right (b i)
  have hdiv_pt : ∀ x ∈ (B : Set _),
      ∑ i : Fin n, fderiv ℝ (fun y ↦ φ y * ∇ u y i) x (b i) =
        2 * η x * rε x * ⟪∇ η x, ∇ u x⟫_ℝ -
          η x ^ 2 * (‖∇ u x‖ ^ 2 / rε x) * tangentialLaplacian u x -
          η x ^ 2 * (rε x + ‖∇ u x‖ ^ 2 / rε x) * (-Δ u x) := fun x hx ↦ by
    have hux := hu_c2.contDiffAt (B.isOpen.mem_nhds hx)
    have hφ_d := hφ_c1.differentiable one_ne_zero x; have hη_d := hη1.differentiable one_ne_zero x
    have hterm : ∀ i : Fin n, fderiv ℝ (fun y ↦ φ y * ∇ u y i) x (b i) =
        ∇ φ x i * ∇ u x i + φ x * fderiv ℝ (∇ u) x (b i) i := fun i ↦ by
      rw [fderiv_fun_mul hφ_d (hasFDerivAt_gradient_coord hux i).differentiableAt,
        (hasFDerivAt_gradient_coord hux i).fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply]
      change φ x * (fderiv ℝ (∇ u) x (b i)) i + ∇ u x i * fderiv ℝ φ x (b i) = _
      rw [← inner_gradient_left, inner_basisFun_right]; ring
    have hsum_id : ∑ i : Fin n, fderiv ℝ (fun y ↦ φ y * ∇ u y i) x (b i) =
        ⟪∇ φ x, ∇ u x⟫_ℝ + φ x * Δ u x := by
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [← laplacian_eq_sum_hessian_diag hux]; congr 1
      rw [← b.sum_inner_mul_inner (∇ φ x) (∇ u x)]
      exact Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [b]; rw [inner_basisFun_right, real_inner_comm, inner_basisFun_right]
    have hrε_g : ∇ rε x = (rε x)⁻¹ • fderiv ℝ (∇ u) x (∇ u x) := by
      have hsq_d : DifferentiableAt ℝ (fun y ↦ ‖∇ u y‖ ^ 2) x :=
        ((hgu_c1.contDiffAt (B.isOpen.mem_nhds hx)).norm_sq ℝ).differentiableAt one_ne_zero
      have heq_norm : (fun y ↦ ‖∇ u y‖ ^ 2) = (2 : ℝ) • fun y ↦ ‖∇ u y‖ ^ 2 / 2 := by
        funext y; simp only [Pi.smul_apply, smul_eq_mul]; ring
      have hga : ∇ (fun y ↦ ‖∇ u y‖ ^ 2 + ε ^ 2) x = (2 : ℝ) • fderiv ℝ (∇ u) x (∇ u x) := by
        rw [show (fun y ↦ ‖∇ u y‖ ^ 2 + ε ^ 2) = (fun y ↦ ‖∇ u y‖ ^ 2) + fun _ ↦ ε ^ 2 from rfl,
          gradient_add hsq_d (differentiableAt_const _), gradient_fun_const, add_zero, heq_norm,
          gradient_const_smul, conj_trivial, gradient_half_norm_sq_gradient hux]
      have hcomp := (Real.hasDerivAt_sqrt
        (add_pos_of_nonneg_of_pos (sq_nonneg ‖∇ u x‖) (sq_pos_of_pos hε)).ne').comp_hasGradientAt
        (g := fun y ↦ ‖∇ u y‖ ^ 2 + ε ^ 2) (hsq_d.add (differentiableAt_const _)).hasGradientAt
      rw [show (Real.sqrt ∘ fun y ↦ ‖∇ u y‖ ^ 2 + ε ^ 2) = rε from rfl,
        show ((fun y ↦ ‖∇ u y‖ ^ 2) + fun _ ↦ ε ^ 2) = fun y ↦ ‖∇ u y‖ ^ 2 + ε ^ 2 from rfl]
        at hcomp
      rw [hcomp.gradient, hga, smul_smul]; congr 1; dsimp only [rε]; field_simp [(hrε_pos x).ne']
    have hφ_g : ∇ φ x = (2 * η x * rε x) • ∇ η x +
        (η x ^ 2 * (rε x)⁻¹) • fderiv ℝ (∇ u) x (∇ u x) := by
      dsimp only [φ]
      rw [gradient_mul_apply (hη_d.fun_pow 2)
          ((hrε_c1.contDiffAt (B.isOpen.mem_nhds hx)).differentiableAt one_ne_zero),
        show (fun y ↦ η y ^ 2) = fun y ↦ η y * η y by funext y; ring,
        gradient_mul_apply hη_d hη_d, ← add_smul, ← two_mul, hrε_g, smul_smul, smul_smul]
      congr 1; rw [mul_comm]
    obtain ⟨h_rad, -⟩ := hessian_radial_identities hux
    rw [hsum_id, hφ_g, inner_add_left, inner_smul_left, inner_smul_left, conj_trivial,
      conj_trivial, h_rad]; dsimp only [φ]; rw [div_eq_mul_inv]; ring
  rw [← setIntegral_congr_fun B.isOpen.measurableSet hdiv_pt,
    integral_finsetSum _ fun i _ ↦ (hWi_int i).1]
  simp [fun i ↦ (hWi_int i).2]

private theorem regularized_grad_laplacian_bound {B : Opens E} {u η : E → ℝ} {Mη MT Mg : ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u B) (hΔ_nonpos : ∀ x ∈ (B : Set _), Δ u x ≤ 0)
    (hu_int : IntegrableOn (fun x ↦ ‖∇ u x‖ ^ 2) (B : Set _) volume)
    (hη1 : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ (B : Set _))
    (hη_mem : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (hMη0 : 0 ≤ Mη) (hMη_grad : ∀ x, ‖∇ η x‖ ≤ Mη)
    (hint_norm_T : IntegrableOn (fun x ↦ η x ^ 2 * ‖∇ u x‖ * |tangentialLaplacian u x|)
      (B : Set _) volume)
    (hint_grad_Δ : IntegrableOn (fun x ↦ η x ^ 2 * ‖∇ u x‖ * (-Δ u x)) (B : Set _) volume)
    (hT_bd : ∀ x ∈ tsupport η, |tangentialLaplacian u x| ≤ MT)
    (hMg_bd : ∀ x ∈ tsupport η, ‖∇ u x‖ ≤ Mg) :
    ∫ x in (B : Set _), η x ^ 2 * ‖∇ u x‖ * (-Δ u x) ≤
      2 * Mη * (∫ x in (B : Set _), ‖∇ u x‖ ^ 2) +
        ∫ x in (B : Set _), η x ^ 2 * ‖∇ u x‖ * |tangentialLaplacian u x| := by
  let K : Set E := tsupport η; have hK : IsCompact K := hηc.isCompact
  have hη2_c1 := hη1.pow 2; have hgu_c1 := contDiffOn_grad hu_c2
  let S₀ : ℝ := 2 * Mη * ∫ x in K, ‖∇ u x‖
  have hS₀_nn : 0 ≤ S₀ := mul_nonneg (mul_nonneg zero_le_two hMη0)
    (setIntegral_nonneg hK.measurableSet fun _ _ ↦ norm_nonneg _)
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let ε : ℝ := δ / (S₀ + 1); have hε : 0 < ε := div_pos hδ (by linarith)
  let rε : E → ℝ := fun x ↦ Real.sqrt (‖∇ u x‖ ^ 2 + ε ^ 2)
  have hrε_pos : ∀ x, 0 < rε x := fun _ ↦ Real.sqrt_pos.2 (by positivity)
  have hrε_sq : ∀ x, rε x ^ 2 = ‖∇ u x‖ ^ 2 + ε ^ 2 := fun _ ↦ Real.sq_sqrt (by positivity)
  have hrε_ge : ∀ x, ‖∇ u x‖ ≤ rε x := fun x ↦
    le_of_sq_le_sq (by rw [hrε_sq x]; linarith [sq_nonneg ε]) (hrε_pos x).le
  have hrε_le : ∀ x, rε x ≤ ‖∇ u x‖ + ε := fun x ↦
    le_of_sq_le_sq (by rw [hrε_sq x]; nlinarith [norm_nonneg (∇ u x), hε.le]) (by positivity)
  have hratio_le : ∀ x, ‖∇ u x‖ ^ 2 / rε x ≤ ‖∇ u x‖ := fun x ↦ by
    rw [sq, mul_div_assoc]
    exact mul_le_of_le_one_right (norm_nonneg _) ((div_le_one (hrε_pos x)).2 (hrε_ge x))
  have hrε_c1 := contDiffOn_sqrt_grad_sq_add hu_c2 hε
  have hzero_total := regularized_div_zero hu_c2 hη1 hηc hηs hε
  have hint1 : IntegrableOn (fun x ↦ 2 * η x * rε x * ⟪∇ η x, ∇ u x⟫_ℝ) (B : Set _) volume :=
    integrableOn_of_continuousOn_zero_outside hK hηs
      (((continuousOn_const.mul hη1.continuous.continuousOn).mul hrε_c1.continuousOn).mul
        ((hη1.continuous_gradient one_ne_zero).continuousOn.inner hgu_c1.continuousOn))
      fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]
  have hint2 : IntegrableOn (fun x ↦ η x ^ 2 * (‖∇ u x‖ ^ 2 / rε x) * tangentialLaplacian u x)
      (B : Set _) volume :=
    integrableOn_compact_support_bound hK B.isOpen.measurableSet
      ((hη2_c1.continuous.aestronglyMeasurable.mul (((hgu_c1.continuousOn.norm.pow 2).div
        hrε_c1.continuousOn fun y _ ↦ (hrε_pos y).ne').aestronglyMeasurable
        B.isOpen.measurableSet)).mul (aestronglyMeasurable_tangentialLaplacian hu_c2))
      (M := 1 ^ 2 * Mg * MT) (fun x hxK ↦ by
        rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (div_nonneg (sq_nonneg _) (hrε_pos x).le)]
        have hη_abs : |η x| ≤ 1 := abs_le.2 ⟨by linarith [(hη_mem x).1], (hη_mem x).2⟩
        have h1 := (hratio_le x).trans (hMg_bd x hxK); have h2 := hT_bd x hxK
        have hMg0 : 0 ≤ Mg := (norm_nonneg _).trans (hMg_bd x hxK)
        gcongr)
      fun x hxK ↦ by simp [image_eq_zero_of_notMem_tsupport hxK]
  have hint3 : IntegrableOn
      (fun x ↦ η x ^ 2 * (rε x + ‖∇ u x‖ ^ 2 / rε x) * (-Δ u x)) (B : Set _) volume :=
    integrableOn_of_continuousOn_zero_outside hK hηs
      ((hη2_c1.continuous.continuousOn.mul (hrε_c1.continuousOn.add
        ((hgu_c1.continuousOn.norm.pow 2).div hrε_c1.continuousOn fun y _ ↦
          (hrε_pos y).ne'))).mul (hu_c2.continuousOn_laplacian B.isOpen).neg)
      fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]
  have hid : ∫ x in (B : Set _), η x ^ 2 * (rε x + ‖∇ u x‖ ^ 2 / rε x) * (-Δ u x) =
      (∫ x in (B : Set _), 2 * η x * rε x * ⟪∇ η x, ∇ u x⟫_ℝ) -
        ∫ x in (B : Set _), η x ^ 2 * (‖∇ u x‖ ^ 2 / rε x) * tangentialLaplacian u x := by
    have hsub1 := integral_sub (hint1.sub hint2) hint3; have hsub2 := integral_sub hint1 hint2
    dsimp only [Pi.sub_apply] at hsub1 hsub2; linarith
  have hlhs_le : ∫ x in (B : Set _), η x ^ 2 * ‖∇ u x‖ * (-Δ u x) ≤
      ∫ x in (B : Set _), η x ^ 2 * (rε x + ‖∇ u x‖ ^ 2 / rε x) * (-Δ u x) :=
    setIntegral_mono_on hint_grad_Δ hint3 B.isOpen.measurableSet fun x hx ↦
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((hrε_ge x).trans
        (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (hrε_pos x).le))) (sq_nonneg _))
        (neg_nonneg.2 (hΔ_nonpos x hx))
  have h_ind_int : IntegrableOn (K.indicator fun y ↦ ‖∇ u y‖) (B : Set _) volume :=
    ((integrable_indicator_iff hK.measurableSet).2
      ((hgu_c1.continuousOn.norm.mono hηs).integrableOn_compact hK)).integrableOn
  have hsplit : ∫ x in (B : Set _),
        (2 * Mη * ‖∇ u x‖ ^ 2 + 2 * Mη * ε * K.indicator (fun y ↦ ‖∇ u y‖) x) =
      2 * Mη * (∫ x in (B : Set _), ‖∇ u x‖ ^ 2) + ε * S₀ := by
    rw [integral_add (hu_int.const_mul (2 * Mη)) (h_ind_int.const_mul (2 * Mη * ε)),
      integral_const_mul, integral_const_mul, setIntegral_indicator hK.measurableSet,
      inter_eq_self_of_subset_right hηs]; dsimp only [S₀]; ring
  have hrhs1_le : ∫ x in (B : Set _), 2 * η x * rε x * ⟪∇ η x, ∇ u x⟫_ℝ ≤
      2 * Mη * (∫ x in (B : Set _), ‖∇ u x‖ ^ 2) + ε * S₀ := by
    rw [← hsplit]; refine setIntegral_mono_on hint1
      ((hu_int.const_mul (2 * Mη)).add (h_ind_int.const_mul (2 * Mη * ε)))
      B.isOpen.measurableSet fun x _ ↦ ?_
    by_cases hxK : x ∈ K
    · have hcs : |⟪∇ η x, ∇ u x⟫_ℝ| ≤ Mη * ‖∇ u x‖ := Real.norm_eq_abs _ ▸
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hMη_grad x) (norm_nonneg _))
      have hη_le1 : |η x| ≤ 1 := abs_le.2 ⟨by linarith [(hη_mem x).1], (hη_mem x).2⟩
      calc 2 * η x * rε x * ⟪∇ η x, ∇ u x⟫_ℝ ≤ |2 * η x * rε x * ⟪∇ η x, ∇ u x⟫_ℝ| := le_abs_self _
        _ = 2 * |η x| * rε x * |⟪∇ η x, ∇ u x⟫_ℝ| := by
            simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (hrε_pos x)]
        _ ≤ 2 * 1 * (‖∇ u x‖ + ε) * (Mη * ‖∇ u x‖) := by have := hrε_le x; gcongr
        _ = 2 * Mη * ‖∇ u x‖ ^ 2 + 2 * Mη * ε * K.indicator (fun y ↦ ‖∇ u y‖) x := by
            rw [indicator_of_mem hxK]; ring
    · rw [image_eq_zero_of_notMem_tsupport hxK, indicator_of_notMem hxK]
      simp only [zero_mul, mul_zero, add_zero]
      exact mul_nonneg (mul_nonneg zero_le_two hMη0) (sq_nonneg _)
  have hrhs2_le : -∫ x in (B : Set _), η x ^ 2 * (‖∇ u x‖ ^ 2 / rε x) * tangentialLaplacian u x ≤
      ∫ x in (B : Set _), η x ^ 2 * ‖∇ u x‖ * |tangentialLaplacian u x| := by
    rw [← integral_neg]; refine setIntegral_mono_on hint2.neg hint_norm_T B.isOpen.measurableSet
      fun x _ ↦ (mul_le_mul_of_nonneg_left (neg_le_abs _) (mul_nonneg (sq_nonneg _)
        (div_nonneg (sq_nonneg _) (hrε_pos x).le))).trans_eq' (by rw [mul_neg]) |>.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hratio_le x) (sq_nonneg _))
          (abs_nonneg _))
  have hεS : ε * S₀ ≤ δ := by
    dsimp only [ε]; rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  linarith

private theorem cutoff_amgm_curvature_bound {B : Opens E} {f : ℝ → ℝ} {u η : E → ℝ}
    {Mη MF : ℝ} (hu : IsClassicalStableSolution B f u) (hf_lip : LocallyLipschitz f)
    (hu_int : IntegrableOn (fun x ↦ ‖∇ u x‖ ^ 2) (B : Set _) volume)
    (hη1 : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ (B : Set _))
    (hη_mem : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (hMη_grad : ∀ x, ‖∇ η x‖ ≤ Mη)
    (hMF0 : 0 ≤ MF) (hG_bd : ∀ x ∈ tsupport η, geometricCurvatureSq u x ≤ MF)
    (hint_norm_T : IntegrableOn (fun x ↦ η x ^ 2 * ‖∇ u x‖ * |tangentialLaplacian u x|)
      (B : Set _) volume)
    (hint_prod : IntegrableOn (fun x ↦ η x ^ 2 * (‖∇ u x‖ * Real.sqrt (geometricCurvatureSq u x)))
      (B : Set _) volume) :
    ∫ x in (B : Set _), η x ^ 2 * (‖∇ u x‖ * Real.sqrt (geometricCurvatureSq u x)) ≤
        (1 + Mη ^ 2) * ∫ x in (B : Set _), ‖∇ u x‖ ^ 2 ∧
      ∫ x in (B : Set _), η x ^ 2 * ‖∇ u x‖ * |tangentialLaplacian u x| ≤
        Real.sqrt n * ((1 + Mη ^ 2) * ∫ x in (B : Set _), ‖∇ u x‖ ^ 2) := by
  let K : Set E := tsupport η; have hK : IsCompact K := hηc.isCompact
  have hη2_c1 := hη1.pow 2; have hgu_c1 := contDiffOn_grad hu.contDiffOn
  have hη_sq_le : ∀ x, η x ^ 2 ≤ 1 := fun x ↦ by nlinarith [(hη_mem x).1, (hη_mem x).2]
  have hSZ : ∫ x in (B : Set _), geometricCurvatureSq u x * η x ^ 2 ≤
      Mη ^ 2 * ∫ x in (B : Set _), ‖∇ u x‖ ^ 2 := by
    have hsz := sternberg_zumbrun_of_isClassicalStableSolution hu hf_lip hη1 hηc hηs
    have hpt : ∀ x, ‖∇ u x‖ ^ 2 * ‖∇ η x‖ ^ 2 ≤ Mη ^ 2 * ‖∇ u x‖ ^ 2 := fun x ↦
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hMη_grad x) 2)
        (sq_nonneg _)).trans_eq (mul_comm _ _)
    have hint_sz : IntegrableOn (fun x ↦ ‖∇ u x‖ ^ 2 * ‖∇ η x‖ ^ 2) (B : Set _) volume :=
      (hu_int.const_mul (Mη ^ 2)).mono'
        (((hgu_c1.continuousOn.norm.pow 2).aestronglyMeasurable B.isOpen.measurableSet).mul
          ((hη1.continuous_gradient one_ne_zero).norm.pow 2).aestronglyMeasurable)
        ((ae_restrict_iff' B.isOpen.measurableSet).2 (ae_of_all _ fun x _ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, sq_abs, sq_abs]; exact hpt x))
    exact hsz.trans ((setIntegral_mono_on hint_sz (hu_int.const_mul (Mη ^ 2))
      B.isOpen.measurableSet fun x _ ↦ hpt x).trans_eq (integral_const_mul _ _))
  have hint_G : IntegrableOn (fun x ↦ geometricCurvatureSq u x * η x ^ 2) (B : Set _) volume :=
    integrableOn_compact_support_bound hK B.isOpen.measurableSet
      (measurable_geometricCurvatureSq.aestronglyMeasurable.mul
        hη2_c1.continuous.aestronglyMeasurable)
      (fun x hxK ↦ by
        rw [abs_mul, abs_pow, abs_of_nonneg (geometricCurvatureSq_nonneg
          (hu.contDiffOn.contDiffAt (B.isOpen.mem_nhds (hηs hxK)))), sq_abs]
        simpa using mul_le_mul (hG_bd x hxK) (hη_sq_le x) (sq_nonneg _) hMF0)
      fun x hxK ↦ by simp [image_eq_zero_of_notMem_tsupport hxK]
  have hint_ηu : IntegrableOn (fun x ↦ η x ^ 2 * ‖∇ u x‖ ^ 2) (B : Set _) volume :=
    hu_int.mono' (hη2_c1.continuous.aestronglyMeasurable.mul
      ((hgu_c1.continuousOn.norm.pow 2).aestronglyMeasurable B.isOpen.measurableSet))
      ((ae_restrict_iff' B.isOpen.measurableSet).2 (ae_of_all _ fun x _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, abs_norm, sq_abs]
        exact mul_le_of_le_one_left (sq_nonneg _) (hη_sq_le x)))
  have hAMGM : ∫ x in (B : Set _), η x ^ 2 * (‖∇ u x‖ * Real.sqrt (geometricCurvatureSq u x)) ≤
      (1 + Mη ^ 2) * ∫ x in (B : Set _), ‖∇ u x‖ ^ 2 := by
    have h1 : ∫ x in (B : Set _), η x ^ 2 * (‖∇ u x‖ * Real.sqrt (geometricCurvatureSq u x)) ≤
        (1 / 2 : ℝ) * ((∫ x in (B : Set _), η x ^ 2 * ‖∇ u x‖ ^ 2) +
          ∫ x in (B : Set _), geometricCurvatureSq u x * η x ^ 2) := by
      rw [← integral_add hint_ηu hint_G, ← integral_const_mul]
      refine setIntegral_mono_on hint_prod ((hint_ηu.add hint_G).const_mul _)
        B.isOpen.measurableSet fun x hx ↦ ?_
      have hG_sq := Real.sq_sqrt (geometricCurvatureSq_nonneg (hu.contDiffOn.contDiffAt
        (B.isOpen.mem_nhds hx)))
      nlinarith [sq_nonneg (‖∇ u x‖ - Real.sqrt (geometricCurvatureSq u x)), sq_nonneg (η x)]
    have hηu_le : ∫ x in (B : Set _), η x ^ 2 * ‖∇ u x‖ ^ 2 ≤ ∫ x in (B : Set _), ‖∇ u x‖ ^ 2 :=
      setIntegral_mono_on hint_ηu hu_int B.isOpen.measurableSet fun x _ ↦
        mul_le_of_le_one_left (sq_nonneg _) (hη_sq_le x)
    nlinarith [setIntegral_nonneg (μ := volume) B.isOpen.measurableSet fun (x : E) _ ↦
      sq_nonneg ‖∇ u x‖, sq_nonneg Mη]
  refine ⟨hAMGM, ?_⟩
  calc ∫ x in (B : Set _), η x ^ 2 * ‖∇ u x‖ * |tangentialLaplacian u x|
      ≤ ∫ x in (B : Set _), Real.sqrt n *
          (η x ^ 2 * (‖∇ u x‖ * Real.sqrt (geometricCurvatureSq u x))) :=
        setIntegral_mono_on hint_norm_T (hint_prod.const_mul _) B.isOpen.measurableSet fun x hx ↦
          (mul_le_mul_of_nonneg_left (abs_tangentialLaplacian_le
            (hu.contDiffOn.contDiffAt (B.isOpen.mem_nhds hx)))
            (mul_nonneg (sq_nonneg _) (norm_nonneg _))).trans_eq (by ring)
    _ = Real.sqrt n * ∫ x in (B : Set _),
          η x ^ 2 * (‖∇ u x‖ * Real.sqrt (geometricCurvatureSq u x)) := integral_const_mul _ _
    _ ≤ Real.sqrt n * ((1 + Mη ^ 2) * ∫ x in (B : Set _), ‖∇ u x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hAMGM (Real.sqrt_nonneg _)

private theorem exists_setIntegral_norm_fderiv_norm_sq_le_ball {r : ℝ} (hr1 : r < 1) :
    ∃ C > 0, ∀ (f : ℝ → ℝ), LocallyLipschitz f → (∀ t, 0 ≤ f t) →
      ∀ (u : E → ℝ), IsClassicalStableSolution ⟨ball 0 1, isOpen_ball⟩ f u →
        IntegrableOn (fun x ↦ ‖∇ u x‖ ^ 2) (ball 0 1) →
        ∫ x in ball (0 : E) r, ‖fderiv ℝ (fun y ↦ ‖∇ u y‖ ^ 2) x‖ ≤
          C * ∫ x in ball (0 : E) 1, ‖∇ u x‖ ^ 2 := by
  obtain ⟨η, Mη, hη, hη_range, hη_one, hηc, hηs, hMη0, _, hMη_grad⟩ :=
    (isCompact_closedBall (0 : E) r).exists_contDiff_cutoff_with_bounds
      isOpen_ball (closedBall_subset_ball hr1)
  have hη_mem : ∀ x, 0 ≤ η x ∧ η x ≤ 1 := fun x ↦ hη_range (mem_range_self x)
  have hη_sq_le : ∀ x, η x ^ 2 ≤ 1 := fun x ↦ by nlinarith [(hη_mem x).1, (hη_mem x).2]
  let K : Set E := tsupport η; have hK : IsCompact K := hηc.isCompact
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
  have hη2_c1 := hη1.pow 2
  refine ⟨4 * Mη + (2 + 4 * Real.sqrt n) * (1 + Mη ^ 2) + 1, by positivity,
    fun f hf_lip hf_nn u hu hu_int ↦ ?_⟩
  let B : Opens E := ⟨ball 0 1, isOpen_ball⟩; have hgu_c1 := contDiffOn_grad hu.contDiffOn
  have hΔ_nonpos : ∀ x ∈ (B : Set _), Δ u x ≤ 0 :=
    fun x hx ↦ by linarith [hu.laplacian_eq hx, hf_nn (u x)]
  obtain ⟨MF₀, hMF₀⟩ := hK.exists_bound_of_continuousOn (f := hessianFrobSq u) fun x hx ↦ by
    have hux := hu.contDiffOn.contDiffAt (B.isOpen.mem_nhds (hηs hx))
    rw [show hessianFrobSq u = fun y ↦ ∑ i : Fin n, ‖∇ (fun z ↦ ∇ u z i) y‖ ^ 2 from
      funext (hessianFrobSq_def u)]
    exact ContinuousAt.continuousWithinAt (tendsto_finsetSum Finset.univ fun i _ ↦
      ((((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp x
        (hux.gradient_right (m := 1) le_rfl)).gradient_right (m := 0)
          le_rfl).continuousAt.norm.pow 2))
  obtain ⟨Mg₀, hMg₀⟩ := hK.exists_bound_of_continuousOn (hgu_c1.continuousOn.mono hηs)
  let MF : ℝ := max MF₀ 0; let Mg : ℝ := max Mg₀ 0
  have hMg_bd : ∀ x ∈ K, ‖∇ u x‖ ≤ Mg := fun x hx ↦ (hMg₀ x hx).trans (le_max_left _ _)
  have hG_bd : ∀ x ∈ K, geometricCurvatureSq u x ≤ MF := fun x hx ↦ by
    have hle : geometricCurvatureSq u x ≤ hessianFrobSq u x := by
      rw [geometricCurvatureSq_def]; split_ifs <;> linarith [div_nonneg (sq_nonneg
        ‖∇ (fun y ↦ ‖∇ u y‖ ^ 2 / 2) x‖) (sq_nonneg ‖∇ u x‖)]
    exact hle.trans ((le_abs_self _).trans
      (by rw [← Real.norm_eq_abs]; exact (hMF₀ x hx).trans (le_max_left _ _)))
  have hT_bd : ∀ x ∈ K, |tangentialLaplacian u x| ≤ Real.sqrt n * Real.sqrt MF := fun x hx ↦
    (abs_tangentialLaplacian_le (hu.contDiffOn.contDiffAt (B.isOpen.mem_nhds (hηs hx)))).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hG_bd x hx)) (Real.sqrt_nonneg _))
  have hint_norm_T : IntegrableOn (fun x ↦ η x ^ 2 * ‖∇ u x‖ * |tangentialLaplacian u x|)
      (B : Set _) volume :=
    integrableOn_compact_support_bound hK B.isOpen.measurableSet
      ((hη2_c1.continuous.aestronglyMeasurable.mul
        (hgu_c1.continuousOn.norm.aestronglyMeasurable B.isOpen.measurableSet)).mul
        (continuous_abs.comp_aestronglyMeasurable
          (aestronglyMeasurable_tangentialLaplacian hu.contDiffOn)))
      (fun x hxK ↦ by
        rw [abs_mul, abs_mul, abs_pow, abs_norm, abs_abs, sq_abs]
        exact mul_le_mul (mul_le_mul (hη_sq_le x) (hMg_bd x hxK) (norm_nonneg _) zero_le_one)
          (hT_bd x hxK) (abs_nonneg _) (by positivity))
      fun x hxK ↦ by simp [image_eq_zero_of_notMem_tsupport hxK]
  have hint_grad_Δ : IntegrableOn (fun x ↦ η x ^ 2 * ‖∇ u x‖ * (-Δ u x)) (B : Set _) volume :=
    integrableOn_of_continuousOn_zero_outside hK hηs
      ((hη2_c1.continuous.continuousOn.mul hgu_c1.continuousOn.norm).mul
        (hu.contDiffOn.continuousOn_laplacian B.isOpen).neg)
      fun x hxK ↦ by simp [image_eq_zero_of_notMem_tsupport hxK]
  have hint_prod : IntegrableOn
      (fun x ↦ η x ^ 2 * (‖∇ u x‖ * Real.sqrt (geometricCurvatureSq u x))) (B : Set _) volume :=
    integrableOn_compact_support_bound hK B.isOpen.measurableSet
      (hη2_c1.continuous.aestronglyMeasurable.mul
        ((hgu_c1.continuousOn.norm.aestronglyMeasurable B.isOpen.measurableSet).mul
          (Real.continuous_sqrt.comp_aestronglyMeasurable
            measurable_geometricCurvatureSq.aestronglyMeasurable)))
      (fun x hxK ↦ by
        rw [abs_mul, abs_mul, abs_pow, abs_norm, abs_of_nonneg (Real.sqrt_nonneg _), sq_abs]
        simpa using mul_le_mul (hη_sq_le x) (mul_le_mul (hMg_bd x hxK)
          (Real.sqrt_le_sqrt (hG_bd x hxK)) (Real.sqrt_nonneg _) (le_max_right Mg₀ 0))
          (by positivity) zero_le_one)
      fun x hxK ↦ by simp [image_eq_zero_of_notMem_tsupport hxK]
  have hgrad_Δ_bound := regularized_grad_laplacian_bound hu.contDiffOn hΔ_nonpos hu_int hη1 hηc hηs
    hη_mem hMη0 hMη_grad hint_norm_T hint_grad_Δ hT_bd hMg_bd
  obtain ⟨hAMGM, hT_amgm⟩ := cutoff_amgm_curvature_bound hu hf_lip hu_int hη1 hηc hηs hη_mem
    hMη_grad (le_max_right MF₀ 0) hG_bd hint_norm_T hint_prod
  have hint_fderiv_B : IntegrableOn (fun x ↦ η x ^ 2 * ‖fderiv ℝ (fun y ↦ ‖∇ u y‖ ^ 2) x‖)
      (B : Set _) volume :=
    integrableOn_of_continuousOn_zero_outside hK hηs
      (hη2_c1.continuous.continuousOn.mul fun x hx ↦
        (((hu.contDiffOn.contDiffAt (B.isOpen.mem_nhds hx)).gradient_right (m := 1)
          le_rfl).norm_sq ℝ).continuousAt_fderiv one_ne_zero |>.norm.continuousWithinAt)
      fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]
  have hstep_r : ∫ x in ball (0 : E) r, ‖fderiv ℝ (fun y ↦ ‖∇ u y‖ ^ 2) x‖ ≤
      ∫ x in (B : Set _), η x ^ 2 * ‖fderiv ℝ (fun y ↦ ‖∇ u y‖ ^ 2) x‖ := by
    rw [show ∫ x in ball (0 : E) r, ‖fderiv ℝ (fun y ↦ ‖∇ u y‖ ^ 2) x‖ =
        ∫ x in ball (0 : E) r, η x ^ 2 * ‖fderiv ℝ (fun y ↦ ‖∇ u y‖ ^ 2) x‖ from
      setIntegral_congr_fun measurableSet_ball fun x hx ↦ by
        rw [interior_subset (hη_one (ball_subset_closedBall hx)), one_pow, one_mul]]
    exact setIntegral_mono_set hint_fderiv_B
      (ae_of_all _ fun _ ↦ mul_nonneg (sq_nonneg _) (norm_nonneg _))
      (Eventually.of_forall (ball_subset_ball hr1.le))
  have hB_bound : ∫ x in (B : Set _), η x ^ 2 * ‖fderiv ℝ (fun y ↦ ‖∇ u y‖ ^ 2) x‖ ≤
      2 * (∫ x in (B : Set _), η x ^ 2 * ‖∇ u x‖ * (-Δ u x)) + 2 * (1 + Real.sqrt n) *
        ∫ x in (B : Set _), η x ^ 2 * (‖∇ u x‖ * Real.sqrt (geometricCurvatureSq u x)) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hint_grad_Δ.const_mul _) (hint_prod.const_mul _)]
    refine setIntegral_mono_on hint_fderiv_B
      ((hint_grad_Δ.const_mul _).add (hint_prod.const_mul _)) B.isOpen.measurableSet fun x hx ↦ ?_
    exact (mul_le_mul_of_nonneg_left (norm_fderiv_grad_norm_sq_le
      (hu.contDiffOn.contDiffAt (B.isOpen.mem_nhds hx)) (hΔ_nonpos x hx))
      (sq_nonneg _)).trans_eq (by ring)
  have hI_nn : 0 ≤ ∫ x in (B : Set _), ‖∇ u x‖ ^ 2 :=
    setIntegral_nonneg B.isOpen.measurableSet fun _ _ ↦ sq_nonneg _
  have hcomb : ∫ x in (B : Set _), η x ^ 2 * ‖fderiv ℝ (fun y ↦ ‖∇ u y‖ ^ 2) x‖ ≤
      (4 * Mη + (2 + 4 * Real.sqrt n) * (1 + Mη ^ 2)) * ∫ x in (B : Set _), ‖∇ u x‖ ^ 2 := by
    nlinarith [Real.sqrt_nonneg n, hB_bound, hgrad_Δ_bound, hT_amgm, hAMGM]
  exact hstep_r.trans (hcomb.trans (mul_le_mul_of_nonneg_right (by linarith) hI_nn))

/-- **Interior $W^{1,1}$ estimate for `‖∇ u‖²`**: for a nonnegative locally Lipschitz
nonlinearity `f` and any classical stable solution `u` to `-Δ u = f(u)` on `ball 0 1` with
`‖∇ u‖² ∈ L¹(ball 0 1)`, `∫_{ball 0 (1/2)} ‖D(‖∇ u‖²)‖ ≤ C(n) ∫_{ball 0 1} ‖∇ u‖²`. -/
theorem exists_setIntegral_norm_fderiv_norm_sq_le :
    ∃ C > 0, ∀ (f : ℝ → ℝ), LocallyLipschitz f → (∀ t, 0 ≤ f t) →
      ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ),
        IsClassicalStableSolution ⟨ball 0 1, isOpen_ball⟩ f u →
        IntegrableOn (fun x ↦ ‖∇ u x‖ ^ 2) (ball 0 1) →
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), ‖fderiv ℝ (fun y ↦ ‖∇ u y‖ ^ 2) x‖ ≤
          C * ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖∇ u x‖ ^ 2 :=
  exists_setIntegral_norm_fderiv_norm_sq_le_ball (by norm_num)

end W11GradSq

/-! ### Section 3: Universal Higher Integrability of `∇ u` -/

section HigherIntegrability

/-- **Higher integrability of the gradient of classical stable solutions**: for `n ≥ 2` and
`p* = n / (n - 1)`, the `L^{2 p*}` norm of `∇ u` on `ball 0 (1 / 2)` is controlled by a
dimensional constant times the `L²` norm of `∇ u` on `ball 0 1`. -/
theorem exists_higher_integrability_gradient_ball {n : ℕ} (hn : 2 ≤ n) :
    ∃ C > 0, ∀ (f : ℝ → ℝ), LocallyLipschitz f → (∀ t, 0 ≤ f t) →
      ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ),
        IsClassicalStableSolution ⟨ball 0 1, isOpen_ball⟩ f u →
        IntegrableOn (fun x ↦ ‖∇ u x‖ ^ 2) (ball 0 1) →
        (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
          ‖∇ u x‖ ^ (2 * ((n : ℝ) / ((n : ℝ) - 1)))) ^ (((n : ℝ) - 1) / (2 * (n : ℝ))) ≤
          C * Real.sqrt (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖∇ u x‖ ^ 2) := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨C₁, hC₁, hW11⟩ :=
    exists_setIntegral_norm_fderiv_norm_sq_le_ball (n := n) (r := 3 / 4) (by norm_num)
  obtain ⟨ζ, Mζ, hζ, hζ_range, hζ_one, hζc, hζs, hMζ0, _, hMζ_grad⟩ :=
    (isCompact_closedBall (0 : E) (1 / 2)).exists_contDiff_cutoff_with_bounds
      isOpen_ball (closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 3 / 4))
  have hζ_mem : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1 := fun x ↦ hζ_range (mem_range_self x)
  have hζ1 : ContDiff ℝ 1 ζ := hζ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
  have hn_lt : (1 : ℝ≥0) < (n : ℝ≥0) := by exact_mod_cast (by omega : 1 < n)
  let pStarNN : ℝ≥0 := NNReal.conjExponent (n : ℝ≥0)
  have hp_conj : NNReal.HolderConjugate (Module.finrank ℝ E : ℝ≥0) pStarNN := by
    rw [finrank_euclideanSpace_fin]; exact NNReal.HolderConjugate.conjExponent hn_lt
  have hpStar_val : (pStarNN : ℝ) = (n : ℝ) / ((n : ℝ) - 1) := by
    dsimp only [pStarNN, NNReal.conjExponent]
    rw [NNReal.coe_div, NNReal.coe_sub hn_lt.le, NNReal.coe_natCast, NNReal.coe_one]
  have hpStar_pos : 0 < (pStarNN : ℝ) := hp_conj.symm.pos
  let C_GNS : ℝ := max (eLpNormLESNormFDerivOneConst (volume : Measure E) pStarNN : ℝ) 1
  have hC_GNS_pos : 0 < C_GNS := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨Real.sqrt (C_GNS * (C₁ + Mζ)), Real.sqrt_pos.2 (mul_pos hC_GNS_pos (by linarith)),
    fun f hf_lip hf_nn u hu hu_int ↦ ?_⟩
  let B : Opens E := ⟨ball 0 1, isOpen_ball⟩
  let w : E → ℝ := fun x ↦ ‖∇ u x‖ ^ 2; let g : E → ℝ := fun x ↦ ζ x * w x
  have hgu_c1 := contDiffOn_grad hu.contDiffOn
  have hw_c1 : ContDiffOn ℝ 1 w B := fun x hx ↦
    ((hgu_c1.contDiffAt (B.isOpen.mem_nhds hx)).norm_sq ℝ).contDiffWithinAt
  have hg_c1 : ContDiff ℝ 1 g := by
    simpa only [g, smul_eq_mul, mul_comm] using hw_c1.contDiff_smul_of_tsupport_subset B.isOpen
      hζ1.contDiffOn (hζs.trans (ball_subset_ball (by norm_num : (3 / 4 : ℝ) ≤ 1)))
  have hg_supp : HasCompactSupport g := hζc.mul_right
  have hDg_memLp : MemLp (fderiv ℝ g) 1 volume :=
    (hg_c1.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (hg_supp.fderiv ℝ)
  have htoReal : lpNorm g pStarNN volume ≤ C_GNS * lpNorm (fderiv ℝ g) 1 volume := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hDg_memLp.eLpNorm_ne_top)
      (MeasureTheory.eLpNorm_le_eLpNorm_fderiv_one (μ := volume) hg_c1 hg_supp hp_conj)
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at hr
    exact hr.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ENNReal.toReal_nonneg)
  rw [lpNorm_nnreal_eq_integral_norm_rpow hp_conj.symm.ne_zero
      hg_c1.continuous.aestronglyMeasurable,
    lpNorm_one_eq_integral_norm (hg_c1.continuous_fderiv one_ne_zero).aestronglyMeasurable]
    at htoReal
  have hg_int_rpow : Integrable (fun x ↦ ‖g x‖ ^ (pStarNN : ℝ)) volume :=
    (hg_c1.continuous.norm.rpow_const fun _ ↦ Or.inr hpStar_pos.le).integrable_of_hasCompactSupport
      (hg_supp.norm.comp_left (g := fun t : ℝ ↦ t ^ (pStarNN : ℝ)) (Real.zero_rpow hpStar_pos.ne'))
  have hLHS_le :
      (∫ x in ball (0 : E) (1 / 2), ‖∇ u x‖ ^ (2 * (pStarNN : ℝ))) ^ ((pStarNN : ℝ)⁻¹) ≤
        (∫ x, ‖g x‖ ^ (pStarNN : ℝ)) ^ ((pStarNN : ℝ)⁻¹) := by
    have hcongr : ∫ x in ball (0 : E) (1 / 2), ‖∇ u x‖ ^ (2 * (pStarNN : ℝ)) =
        ∫ x in ball (0 : E) (1 / 2), ‖g x‖ ^ (pStarNN : ℝ) :=
      setIntegral_congr_fun measurableSet_ball fun x hx ↦ by
        have hζx : ζ x = 1 := interior_subset (hζ_one (ball_subset_closedBall hx))
        rw [show g x = ‖∇ u x‖ ^ 2 by dsimp only [g, w]; rw [hζx, one_mul],
          Real.norm_of_nonneg (sq_nonneg _), ← Real.rpow_natCast ‖∇ u x‖ 2,
          ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]
    refine Real.rpow_le_rpow (setIntegral_nonneg measurableSet_ball fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) _) ?_ (inv_nonneg.2 hpStar_pos.le)
    rw [hcongr]
    exact setIntegral_le_integral hg_int_rpow
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  have hball34_sub : ball (0 : E) (3 / 4) ⊆ (B : Set _) := ball_subset_ball (by norm_num)
  have hint_Dw34 : IntegrableOn (fun x ↦ ‖fderiv ℝ w x‖) (ball (0 : E) (3 / 4)) volume :=
    ((show ContinuousOn (fun x ↦ ‖fderiv ℝ w x‖) (closedBall (0 : E) (3 / 4)) from fun x hx ↦
      ((hw_c1.contDiffAt (B.isOpen.mem_nhds (closedBall_subset_ball (by norm_num)
        hx))).continuousAt_fderiv one_ne_zero).norm.continuousWithinAt).integrableOn_compact
      (isCompact_closedBall 0 (3 / 4))).mono_set ball_subset_closedBall
  have hRHS_le : ∫ x, ‖fderiv ℝ g x‖ ≤ (C₁ + Mζ) * ∫ x in (B : Set _), ‖∇ u x‖ ^ 2 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [fderiv_of_notMem_tsupport ℝ fun h ↦ hx ((tsupport_mul_subset_left.trans hζs) h),
        norm_zero]]
    have hint_Dg34 : IntegrableOn (fun x ↦ ‖fderiv ℝ g x‖) (ball (0 : E) (3 / 4)) volume :=
      ((hg_c1.continuous_fderiv one_ne_zero).norm.integrable_of_hasCompactSupport
        (hg_supp.fderiv ℝ).norm).integrableOn
    have hpt : ∀ x ∈ ball (0 : E) (3 / 4), ‖fderiv ℝ g x‖ ≤ ‖fderiv ℝ w x‖ + Mζ * w x :=
      fun x hx ↦ by
        have hw_d :=
          (hw_c1.contDiffAt (B.isOpen.mem_nhds (hball34_sub hx))).differentiableAt one_ne_zero
        rw [show fderiv ℝ g x = ζ x • fderiv ℝ w x + w x • fderiv ℝ ζ x by
          simpa only [g, smul_eq_mul] using fderiv_fun_mul (hζ1.differentiable one_ne_zero x) hw_d]
        have hζ1' : |ζ x| ≤ 1 := abs_le.2 ⟨by linarith [(hζ_mem x).1], (hζ_mem x).2⟩
        have hfζ : ‖fderiv ℝ ζ x‖ ≤ Mζ := (norm_gradient_eq_norm_fderiv ζ x) ▸ hMζ_grad x
        calc ‖ζ x • fderiv ℝ w x + w x • fderiv ℝ ζ x‖
            ≤ |ζ x| * ‖fderiv ℝ w x‖ + |w x| * ‖fderiv ℝ ζ x‖ :=
              (norm_add_le _ _).trans_eq (by simp only [norm_smul, Real.norm_eq_abs])
          _ ≤ 1 * ‖fderiv ℝ w x‖ + w x * Mζ := by
              rw [abs_of_nonneg (by positivity : 0 ≤ w x)]; gcongr
          _ = ‖fderiv ℝ w x‖ + Mζ * w x := by ring
    have hw34_le : ∫ x in ball (0 : E) (3 / 4), w x ≤ ∫ x in (B : Set _), ‖∇ u x‖ ^ 2 :=
      setIntegral_mono_set hu_int (ae_of_all _ fun _ ↦ sq_nonneg _) hball34_sub.eventuallySubset
    have hDw34_le := hW11 f hf_lip hf_nn u hu hu_int; dsimp only [B, Opens.coe_mk, w] at hw34_le ⊢
    calc ∫ x in ball (0 : E) (3 / 4), ‖fderiv ℝ g x‖
        ≤ ∫ x in ball (0 : E) (3 / 4), (‖fderiv ℝ w x‖ + Mζ * w x) :=
          setIntegral_mono_on hint_Dg34 (hint_Dw34.add ((hu_int.mono_set hball34_sub).const_mul _))
            measurableSet_ball hpt
      _ = (∫ x in ball (0 : E) (3 / 4), ‖fderiv ℝ w x‖) + Mζ * ∫ x in ball (0 : E) (3 / 4), w x :=
          by rw [integral_add hint_Dw34 ((hu_int.mono_set hball34_sub).const_mul _),
            integral_const_mul]
      _ ≤ (C₁ + Mζ) * ∫ x in ball (0 : E) 1, ‖∇ u x‖ ^ 2 := by nlinarith
  have hcomb : (∫ x in ball (0 : E) (1 / 2), ‖∇ u x‖ ^ (2 * (pStarNN : ℝ))) ^ ((pStarNN : ℝ)⁻¹) ≤
      (C_GNS * (C₁ + Mζ)) * ∫ x in (B : Set _), ‖∇ u x‖ ^ 2 :=
    (hLHS_le.trans (htoReal.trans (mul_le_mul_of_nonneg_left hRHS_le hC_GNS_pos.le))).trans_eq
      (by ring)
  have hsqrt := Real.sqrt_le_sqrt hcomb
  rwa [Real.sqrt_mul (mul_nonneg hC_GNS_pos.le (by linarith)), Real.sqrt_eq_rpow,
    ← Real.rpow_mul (setIntegral_nonneg measurableSet_ball
      fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    show ((pStarNN : ℝ)⁻¹) * (1 / 2 : ℝ) = ((n : ℝ) - 1) / (2 * (n : ℝ)) by
      rw [hpStar_val]; field_simp, hpStar_val] at hsqrt

end HigherIntegrability

/-! ### Section 4: Scale-Invariant $L^2$-to-$L^1$ Gradient Bound -/

section L2ToL1

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

private abbrev HigherIntBound (n : ℕ) (C_hi : ℝ) : Prop :=
  ∀ (f : ℝ → ℝ), LocallyLipschitz f → (∀ t, 0 ≤ f t) →
    ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ),
      IsClassicalStableSolution ⟨ball 0 1, isOpen_ball⟩ f u →
      IntegrableOn (fun x ↦ ‖∇ u x‖ ^ 2) (ball 0 1) →
      (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
        ‖∇ u x‖ ^ (2 * ((n : ℝ) / ((n : ℝ) - 1)))) ^ (((n : ℝ) - 1) / (2 * (n : ℝ))) ≤
        C_hi * Real.sqrt (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖∇ u x‖ ^ 2)

private theorem gradient_comp_add_smul (y : E) {t : ℝ} {u : E → ℝ} {x : E}
    (hu : DifferentiableAt ℝ u (t • x + y)) :
    ∇ (fun z ↦ u (t • z + y)) x = t • ∇ u (t • x + y) := by
  have hcomp : HasFDerivAt (fun z ↦ u (t • z + y))
      ((fderiv ℝ u (t • x + y)).comp (t • ContinuousLinearMap.id ℝ _)) x :=
    hu.hasFDerivAt.comp x (((hasFDerivAt_id x).const_smul t).add_const y)
  apply (toDual ℝ _).injective; ext w
  rw [toDual_gradient, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul,
    smul_eq_mul, toDual_gradient]

private theorem locallyLipschitz_const_mul {c : ℝ} (hc : 0 ≤ c) {f : ℝ → ℝ}
    (hf : LocallyLipschitz f) : LocallyLipschitz (fun s ↦ c * f s) := fun x ↦ by
  obtain ⟨K, s, hs, hK⟩ := hf x; refine ⟨c.toNNReal * K, s, hs, fun a ha b hb ↦ ?_⟩
  have hdist := hK ha hb; rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq] at hdist ⊢
  rw [show |c * f a - c * f b| = (c.toNNReal : ℝ) * |f a - f b| by
    rw [← mul_sub, abs_mul, abs_of_nonneg hc, Real.coe_toNNReal c hc],
    ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
  calc (c.toNNReal : ENNReal) * ENNReal.ofReal |f a - f b|
      ≤ (c.toNNReal : ENNReal) * (↑K * ENNReal.ofReal |a - b|) :=
        mul_le_mul_of_nonneg_left hdist (by positivity)
    _ = ↑(c.toNNReal * K) * ENNReal.ofReal |a - b| := by rw [← mul_assoc, ← ENNReal.coe_mul]

private theorem setIntegral_ball_comp_add_smul_any (y : E) {R t : ℝ} (ht : 0 < t) (g : E → ℝ) :
    ∫ z in ball y R, g z = t ^ n * ∫ x in ball 0 (R / t), g (t • x + y) := by
  let h : E → ℝ := (ball y R).indicator g
  have hh_ind : ∀ x, h (t • x + y) = (ball 0 (R / t)).indicator (fun w ↦ g (t • w + y)) x := by
    intro x; have hiff : t • x + y ∈ ball y R ↔ x ∈ ball (0 : E) (R / t) := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg ht.le,
        mem_ball_zero_iff, lt_div_iff₀' ht]
    by_cases hx : x ∈ ball (0 : E) (R / t)
    · simp only [h, indicator_of_mem hx, indicator_of_mem (hiff.2 hx)]
    · simp only [h, indicator_of_notMem hx, indicator_of_notMem (mt hiff.1 hx)]
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  simp_rw [← hh_ind]; rw [← integral_add_right_eq_self h y]
  have hscale := Measure.integral_comp_smul volume (fun w ↦ h (w + y)) t
  rw [finrank_euclideanSpace_fin, abs_inv, abs_of_nonneg (pow_nonneg ht.le n),
    smul_eq_mul] at hscale
  exact (inv_mul_eq_iff_eq_mul₀ (pow_ne_zero n ht.ne')).1 hscale.symm

private theorem setIntegral_norm_gradient_rpow_scale (y : E) {t R p : ℝ} (ht : 0 < t)
    {u : E → ℝ} (hu : ContDiffOn ℝ 1 u (ball y (t * R))) :
    ∫ x in ball (0 : E) R, ‖∇ (fun z ↦ u (t • z + y)) x‖ ^ p =
      t ^ (p - (n : ℝ)) * ∫ z in ball y (t * R), ‖∇ u z‖ ^ p := by
  have h1 : ∫ x in ball (0 : E) R, ‖∇ (fun z ↦ u (t • z + y)) x‖ ^ p =
      t ^ p * ∫ x in ball (0 : E) R, ‖∇ u (t • x + y)‖ ^ p := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
    have hx' : t • x + y ∈ ball y (t * R) := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg ht.le]
      exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hx) ht
    rw [gradient_comp_add_smul y ((hu.contDiffAt (isOpen_ball.mem_nhds hx')).differentiableAt
      one_ne_zero), norm_smul, Real.norm_of_nonneg ht.le, Real.mul_rpow ht.le (norm_nonneg _)]
  have h2 := setIntegral_ball_comp_add_smul_any y ht (fun z ↦ ‖∇ u z‖ ^ p) (R := t * R)
  rw [mul_div_cancel_left₀ R ht.ne'] at h2
  have h3 : ∫ x in ball (0 : E) R, ‖∇ u (t • x + y)‖ ^ p =
      t ^ (-(n : ℝ)) * ∫ z in ball y (t * R), ‖∇ u z‖ ^ p := by
    rw [h2, Real.rpow_neg ht.le, Real.rpow_natCast, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero n ht.ne'), one_mul]
  rw [h1, h3, ← mul_assoc, ← Real.rpow_add ht, sub_eq_add_neg]

private theorem setIntegral_iUnion_fin_le {F : Type*} [MeasurableSpace F] {μ : Measure F}
    {g : F → ℝ} (hg : ∀ x, 0 ≤ g x) {m : ℕ} {s : Fin m → Set F}
    (hs : ∀ i, MeasurableSet (s i)) (hint : ∀ i, IntegrableOn g (s i) μ) :
    ∫ x in ⋃ i, s i, g x ∂μ ≤ ∑ i, ∫ x in s i, g x ∂μ := by
  have hfin : ∀ t : Finset (Fin m),
      ∫ x in ⋃ i ∈ t, s i, g x ∂μ ≤ ∑ i ∈ t, ∫ x in s i, g x ∂μ := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      have hU_int : IntegrableOn g (⋃ i ∈ t, s i) μ := integrableOn_finset_iUnion.2 fun i _ ↦ hint i
      rw [Set.union_sdiff_self.symm, setIntegral_union disjoint_sdiff_self_right
        ((Finset.measurableSet_biUnion t fun i _ ↦ hs i).diff (hs a)) (hint a)
        (hU_int.mono_set Set.sdiff_subset)]
      linarith [setIntegral_mono_set hU_int (ae_of_all _ hg)
        (Eventually.of_forall (sdiff_subset (t := s a)))]
  simpa using hfin Finset.univ

private theorem memLp_norm_gradient_rpow_ball {z : E} {r α q : ℝ} (hα : 0 ≤ α) {u : E → ℝ}
    (hgu : ContinuousOn (∇ u) (closedBall z r)) :
    MemLp (fun w ↦ ‖∇ u w‖ ^ α) (ENNReal.ofReal q) (volume.restrict (ball z r)) := by
  have : IsFiniteMeasure (volume.restrict (ball z r)) :=
    isFiniteMeasure_restrict.2 isBounded_ball.measure_lt_top.ne
  obtain ⟨M, hM⟩ := (isCompact_closedBall z r).exists_bound_of_continuousOn
    (hgu.norm.rpow_const fun _ _ ↦ Or.inr hα)
  refine MemLp.of_bound ((hgu.mono ball_subset_closedBall |>.norm.rpow_const
    fun _ _ ↦ Or.inr hα).aestronglyMeasurable measurableSet_ball) (max M 0) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
  exact (hM w (ball_subset_closedBall hw)).trans (le_max_left _ _)

private theorem antitone_l2_le_l1_interval {g : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hg_cont : ContinuousOn g (Icc (-t) t)) (hg_anti : AntitoneOn g (Icc (-t) t)) :
    Real.sqrt (∫ s in ball (0 : ℝ) (t / 2), |g s| ^ 2) ≤
      2 * t ^ (-(1 : ℝ) / 2) * ∫ r in ball (0 : ℝ) t, |g r| := by
  have hball_eq_Ioo : ∀ R : ℝ, ball (0 : ℝ) R = Ioo (-R) R :=
    fun R ↦ by ext s; simp [mem_ball, abs_lt]
  have hint_ball_t : IntervalIntegrable (fun r ↦ |g r|) volume (-t) t :=
    (hg_cont.abs.mono (by rw [uIcc_of_le (by linarith)])).intervalIntegrable
  let M₁ : ℝ := ∫ r in ball (0 : ℝ) t, |g r|
  have hM₁_eq : M₁ = ∫ r in (-t)..t, |g r| := by
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo, ← hball_eq_Ioo]
  have hM₁_nn : 0 ≤ M₁ := setIntegral_nonneg measurableSet_ball fun _ _ ↦ abs_nonneg _
  have hpt_bound : ∀ s ∈ ball (0 : ℝ) (t / 2), |g s| ≤ (2 / t) * M₁ := fun s hs ↦ by
    rw [hball_eq_Ioo] at hs
    have hs_mem : s ∈ Icc (-t) t := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hseg : ∀ a b : ℝ, -t ≤ a → a ≤ b → b ≤ t →
        (∀ r ∈ Icc a b, |g s| ≤ |g r|) → (b - a) * |g s| ≤ M₁ := fun a b ha hab hb hle ↦ by
      have h1 : (b - a) * |g s| ≤ ∫ r in a..b, |g r| := by
        rw [← smul_eq_mul, ← intervalIntegral.integral_const]
        exact intervalIntegral.integral_mono_on hab intervalIntegrable_const
          (hint_ball_t.mono_set (uIcc_subset_uIcc (mem_uIcc.2 (Or.inl ⟨ha, by linarith⟩))
            (mem_uIcc.2 (Or.inl ⟨by linarith, hb⟩)))) fun r hr ↦ hle r (uIcc_of_le hab ▸ hr)
      exact h1.trans (hM₁_eq ▸ intervalIntegral.integral_mono_interval ha hab hb
        (ae_of_all _ fun _ ↦ abs_nonneg _) hint_ball_t)
    have hhalf_le : (t / 2) * |g s| ≤ M₁ := by
      rcases le_total 0 (g s) with hpos | hneg
      · exact (mul_le_mul_of_nonneg_right (by linarith [hs.1]) (abs_nonneg _)).trans
          (hseg (-t) s le_rfl (by linarith [hs.1]) hs_mem.2 fun r hr ↦ by
            have hm := hg_anti ⟨hr.1, hr.2.trans hs_mem.2⟩ hs_mem hr.2
            rw [abs_of_nonneg hpos, abs_of_nonneg (hpos.trans hm)]; exact hm)
      · exact (mul_le_mul_of_nonneg_right (by linarith [hs.2]) (abs_nonneg _)).trans
          (hseg s t hs_mem.1 (by linarith [hs.2]) le_rfl fun r hr ↦ by
            have hm := hg_anti hs_mem ⟨hs_mem.1.trans hr.1, hr.2⟩ hr.1
            rw [abs_of_nonpos hneg, abs_of_nonpos (hm.trans hneg)]; linarith)
    calc |g s| = (2 / t) * ((t / 2) * |g s|) := by field_simp [ht.ne']
      _ ≤ (2 / t) * M₁ := mul_le_mul_of_nonneg_left hhalf_le (by positivity)
  have hsq_int : ∫ s in ball (0 : ℝ) (t / 2), |g s| ^ 2 ≤ 4 * t⁻¹ * M₁ ^ 2 := by
    have hint_sq : IntegrableOn (fun s ↦ |g s| ^ 2) (ball (0 : ℝ) (t / 2)) volume :=
      ((hg_cont.abs.pow 2).mono fun s hs ↦ by
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hs
        exact ⟨by linarith [abs_le.1 hs], by linarith [abs_le.1 hs]⟩).integrableOn_compact
        (isCompact_closedBall 0 (t / 2)) |>.mono_set ball_subset_closedBall
    have hvol : volume.real (ball (0 : ℝ) (t / 2)) = t := by
      rw [hball_eq_Ioo, measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]; ring
    calc ∫ s in ball (0 : ℝ) (t / 2), |g s| ^ 2
        ≤ ∫ _ in ball (0 : ℝ) (t / 2), ((2 / t) * M₁) ^ 2 :=
          setIntegral_mono_on hint_sq (integrableOn_const isBounded_ball.measure_lt_top.ne)
            measurableSet_ball fun s hs ↦ pow_le_pow_left₀ (abs_nonneg _) (hpt_bound s hs) 2
      _ = 4 * t⁻¹ * M₁ ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, hvol]; field_simp [ht.ne']; ring
  refine (Real.sqrt_le_sqrt hsq_int).trans_eq ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two, Real.sqrt_sq hM₁_nn,
    Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_mul ht.le]; congr 1; norm_num

private theorem exists_l2_le_l1_gradient_ball_one :
    ∃ C > 0, ∀ (f : ℝ → ℝ), LocallyLipschitz f → (∀ t, 0 ≤ f t) →
      ∀ (y : EuclideanSpace ℝ (Fin 1)) (t : ℝ), 0 < t →
      ∀ (u : EuclideanSpace ℝ (Fin 1) → ℝ),
        IsClassicalStableSolution ⟨ball y (2 * t), isOpen_ball⟩ f u →
        Real.sqrt (∫ x in ball y (t / 2), ‖∇ u x‖ ^ 2) ≤
          C * t ^ (-((1 : ℝ)) / 2) * ∫ x in ball y t, ‖∇ u x‖ := by
  refine ⟨2, by norm_num, fun f _ hf_nn y t ht u hu ↦ ?_⟩
  let b₀ := EuclideanSpace.basisFun (Fin 1) ℝ 0
  have hb₀_norm : ‖b₀‖ = 1 := (EuclideanSpace.basisFun (Fin 1) ℝ).orthonormal.norm_eq_one 0
  let L : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun s ↦ s • b₀, invFun := fun x ↦ x 0
      map_add' := fun a b ↦ add_smul a b b₀, map_smul' := fun a b ↦ smul_assoc a b b₀
      left_inv := fun s ↦ by simp [b₀, EuclideanSpace.basisFun_apply]
      right_inv := fun x ↦ by ext i; fin_cases i; simp [b₀, EuclideanSpace.basisFun_apply]
      norm_map' := fun s ↦ by simp [norm_smul, hb₀_norm] }
  have hint_eq : ∀ (R : ℝ) (g : EuclideanSpace ℝ (Fin 1) → ℝ),
      ∫ x in ball y R, g x = ∫ s in ball (0 : ℝ) R, g (y + s • b₀) := fun R g ↦ by
    have hpre : L ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 1)) R = ball (0 : ℝ) R := by
      ext s; simp [mem_ball, dist_eq_norm]
    rw [← integral_indicator measurableSet_ball]
    have htrans : ∫ x, (ball y R).indicator g x =
        ∫ z, (ball (0 : EuclideanSpace ℝ (Fin 1)) R).indicator (fun q ↦ g (y + q)) z := by
      rw [← integral_add_left_eq_self ((ball y R).indicator g) y]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      by_cases hz : z ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) R
      · simp [hz, show y + z ∈ ball y R by simpa [mem_ball, dist_eq_norm] using hz]
      · simp [hz, show y + z ∉ ball y R from fun h ↦ hz (by simpa [mem_ball, dist_eq_norm] using h)]
    rw [htrans, integral_indicator measurableSet_ball, ← hpre]
    exact (L.measurePreserving.setIntegral_preimage_emb L.toMeasurableEquiv.measurableEmbedding
      (fun q ↦ g (y + q)) (ball (0 : EuclideanSpace ℝ (Fin 1)) R)).symm
  have hnorm_inner : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ = |⟪v, b₀⟫_ℝ| := fun v ↦ by
    have hv := (EuclideanSpace.basisFun (Fin 1) ℝ).sum_repr' v; rw [Fin.sum_univ_one] at hv
    conv_lhs => rw [← hv]; rw [norm_smul, Real.norm_eq_abs, hb₀_norm, mul_one, real_inner_comm]
  let w : ℝ → ℝ := fun s ↦ u (y + s • b₀)
  have hmem_2t : ∀ s ∈ Ioo (-2 * t) (2 * t), y + s • b₀ ∈ ball y (2 * t) := fun s hs ↦ by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hb₀_norm, mul_one]
    exact abs_lt.2 ⟨by linarith [hs.1], hs.2⟩
  have hline_deriv : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ y + r • b₀) b₀ s := fun s ↦ by
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const b₀).const_add y
  have hderiv_w_eq : Set.EqOn (deriv w) (fun s ↦ ⟪∇ u (y + s • b₀), b₀⟫_ℝ) (Ioo (-2 * t) (2 * t)) :=
    fun s hs ↦ (by
      simpa only [Function.comp_def, inner_gradient_left] using
        ((hu.contDiffOn.contDiffAt (isOpen_ball.mem_nhds (hmem_2t s hs))).differentiableAt
          (by norm_num)).hasFDerivAt.comp_hasDerivAt s (hline_deriv s) :
        HasDerivAt w ⟪∇ u (y + s • b₀), b₀⟫_ℝ s).deriv
  have hdw' : ∀ s ∈ Ioo (-2 * t) (2 * t), HasDerivAt (fun r ↦ ⟪∇ u (y + r • b₀), b₀⟫_ℝ)
      (⟪fderiv ℝ (∇ u) (y + s • b₀) b₀, b₀⟫_ℝ) s := fun s hs ↦ by
    have hgu_d := ((hu.contDiffOn.contDiffAt (isOpen_ball.mem_nhds
      (hmem_2t s hs))).gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
    have h1 : HasDerivAt (fun r ↦ ∇ u (y + r • b₀)) (fderiv ℝ (∇ u) (y + s • b₀) b₀) s := by
      simpa only [Function.comp_def] using hgu_d.hasFDerivAt.comp_hasDerivAt s (hline_deriv s)
    simpa only [inner_zero_right, zero_add] using h1.inner ℝ (hasDerivAt_const s b₀)
  have hsub : Icc (-t) t ⊆ Ioo (-2 * t) (2 * t) :=
    fun _ hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hdw_cont : ContinuousOn (deriv w) (Icc (-t) t) := by
    refine ContinuousOn.congr (fun s hs ↦ ?_) (hderiv_w_eq.mono hsub)
    have hux := hu.contDiffOn.contDiffAt (isOpen_ball.mem_nhds (hmem_2t s (hsub hs)))
    exact (((hux.gradient_right (m := 1) le_rfl).continuousAt.comp_of_eq
      (by fun_prop : ContinuousAt (fun r : ℝ ↦ y + r • b₀) s) rfl).inner
      continuousAt_const).continuousWithinAt
  have hanti : AntitoneOn (deriv w) (Icc (-t) t) := by
    have hdw_at : ∀ s ∈ interior (Icc (-t) t), HasDerivAt (deriv w) (Δ u (y + s • b₀)) s := by
      intro s hs; have hs2 := hsub (interior_subset hs)
      have hux := hu.contDiffOn.contDiffAt (isOpen_ball.mem_nhds (hmem_2t s hs2))
      have hlap : ⟪fderiv ℝ (∇ u) (y + s • b₀) b₀, b₀⟫_ℝ = Δ u (y + s • b₀) := by
        rw [laplacian_eq_sum_hessian_diag hux, Fin.sum_univ_one]; exact inner_basisFun_right _ 0
      exact hlap ▸ (hdw' s hs2).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_Ioo.mem_nhds hs2) hderiv_w_eq)
    refine antitoneOn_of_deriv_nonpos (convex_Icc (-t) t) hdw_cont
      (fun s hs ↦ (hdw_at s hs).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [(hdw_at s hs).deriv]
    linarith [hu.laplacian_eq (hmem_2t s (hsub (interior_subset hs))), hf_nn (u (y + s • b₀))]
  have heq_ball_int : ∀ (R : ℝ) (p : ℕ), R ≤ t →
      ∫ x in ball y R, ‖∇ u x‖ ^ p = ∫ s in ball (0 : ℝ) R, |deriv w s| ^ p := fun R p hR ↦ by
    rw [hint_eq R (fun x ↦ ‖∇ u x‖ ^ p)]
    refine setIntegral_congr_fun measurableSet_ball fun s hs ↦ ?_
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at hs
    rw [hnorm_inner, hderiv_w_eq ⟨by linarith [hs.1], by linarith [hs.2]⟩]
  rw [heq_ball_int (t / 2) 2 (by linarith),
    show ∫ x in ball y t, ‖∇ u x‖ = ∫ r in ball (0 : ℝ) t, |deriv w r| by
      simpa only [pow_one] using heq_ball_int t 1 le_rfl]
  exact antitone_l2_le_l1_interval ht hdw_cont hanti

private theorem higher_integrability_rescaled (hn : 2 ≤ n) {C_hi : ℝ} (h_hi : HigherIntBound n C_hi)
    {f : ℝ → ℝ} (hf_lip : LocallyLipschitz f) (hf_nn : ∀ t, 0 ≤ f t) {u : E → ℝ}
    (hu : IsClassicalStableSolution ⟨ball 0 2, isOpen_ball⟩ f u)
    {z : E} {ρ : ℝ} (hρ : 0 < ρ) (hzr : ball z ρ ⊆ ball (0 : E) 1) :
    (∫ w in ball z (ρ / 2), ‖∇ u w‖ ^ (2 * ((n : ℝ) / ((n : ℝ) - 1)))) ^
        (((n : ℝ) - 1) / (2 * (n : ℝ))) ≤
      C_hi * ρ ^ (-(1 : ℝ) / 2) * Real.sqrt (∫ w in ball z ρ, ‖∇ u w‖ ^ 2) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  let pStar : ℝ := (n : ℝ) / ((n : ℝ) - 1); let B₂ : Opens E := ⟨ball 0 2, isOpen_ball⟩
  have hgu_cont := (contDiffOn_grad hu.contDiffOn (B := B₂)).continuousOn
  have hzr2 : ball z ρ ⊆ ball (0 : E) 2 := hzr.trans (ball_subset_ball (by norm_num))
  have hzh2 : ball z (ρ / 2) ⊆ ball (0 : E) 1 := (ball_subset_ball (by linarith)).trans hzr
  let v : E → ℝ := fun x ↦ u (ρ • x + z)
  have hv_sol : IsClassicalStableSolution ⟨ball 0 1, isOpen_ball⟩ (fun s ↦ ρ ^ 2 * f s) v := by
    simpa only [div_self hρ.ne'] using (hu.mono hzr2).comp_add_smul hρ
  have hv_int : IntegrableOn (fun x ↦ ‖∇ v x‖ ^ 2) (ball 0 1) volume := by
    have hmap : MapsTo (fun x : E ↦ ρ • x + z) (closedBall 0 1) B₂ := fun x hx ↦
      ((closure_ball z hρ.ne' ▸ closure_minimal (hzr.trans ball_subset_closedBall)
        isClosed_closedBall) (by
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right, norm_smul,
            Real.norm_of_nonneg hρ.le]
          exact mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.1 hx))).trans_lt
        (by norm_num : (1 : ℝ) < 2)
    have hc : ContinuousOn (fun x ↦ ρ ^ 2 * ‖∇ u (ρ • x + z)‖ ^ 2) (closedBall 0 1) :=
      ((hgu_cont.comp ((continuous_const_smul ρ).add continuous_const).continuousOn
        hmap).norm.pow 2).const_mul _
    refine ((hc.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      ball_subset_closedBall).congr_fun (fun x hx ↦ Eq.symm (by
        have hx' : ρ • x + z ∈ B₂ := hmap (ball_subset_closedBall hx)
        rw [show v = fun w ↦ u (ρ • w + z) from rfl, gradient_comp_add_smul z
          ((hu.contDiffOn.contDiffAt (B₂.isOpen.mem_nhds hx')).differentiableAt (by norm_num)),
          norm_smul, Real.norm_of_nonneg hρ.le, mul_pow])) measurableSet_ball
  have hhi_v := h_hi (fun s ↦ ρ ^ 2 * f s) (locallyLipschitz_const_mul (sq_nonneg ρ) hf_lip)
    (fun s ↦ mul_nonneg (sq_nonneg ρ) (hf_nn s)) v hv_sol hv_int
  have hlhs_v := setIntegral_norm_gradient_rpow_scale z (R := 1 / 2) (p := 2 * pStar) hρ <| by
    rw [show ρ * (1 / 2) = ρ / 2 by ring]
    exact (hu.contDiffOn.of_le (by norm_num)).mono (hzh2.trans (ball_subset_ball (by norm_num)))
  have hrhs_v := setIntegral_norm_gradient_rpow_scale z (R := 1) (p := 2) hρ
    (by rw [mul_one]; exact (hu.contDiffOn.of_le (by norm_num)).mono hzr2)
  rw [show ρ * (1 / 2) = ρ / 2 by ring] at hlhs_v; rw [mul_one] at hrhs_v
  have hL_eq : (∫ x in ball (0 : E) (1 / 2), ‖∇ v x‖ ^ (2 * pStar)) ^
        (((n : ℝ) - 1) / (2 * (n : ℝ))) =
      ρ ^ (1 - ((n : ℝ) - 1) / 2) *
        (∫ w in ball z (ρ / 2), ‖∇ u w‖ ^ (2 * pStar)) ^ (((n : ℝ) - 1) / (2 * (n : ℝ))) := by
    rw [hlhs_v, Real.mul_rpow (Real.rpow_nonneg hρ.le _) (setIntegral_nonneg measurableSet_ball
        fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _), ← Real.rpow_mul hρ.le,
      show (2 * pStar - (n : ℝ)) * (((n : ℝ) - 1) / (2 * (n : ℝ))) = 1 - ((n : ℝ) - 1) / 2 by
        dsimp only [pStar]; field_simp [hn1, hn0]]
  have hR_eq : Real.sqrt (∫ x in ball (0 : E) 1, ‖∇ v x‖ ^ 2) =
      ρ ^ (1 - (n : ℝ) / 2) * Real.sqrt (∫ w in ball z ρ, ‖∇ u w‖ ^ 2) := by
    simp_rw [← Real.rpow_two]; rw [hrhs_v, Real.sqrt_mul (Real.rpow_nonneg hρ.le _),
      Real.sqrt_eq_rpow, ← Real.rpow_mul hρ.le,
      show (2 - (n : ℝ)) * (1 / 2 : ℝ) = 1 - (n : ℝ) / 2 by ring]
  change (∫ x in ball (0 : E) (1 / 2), ‖∇ v x‖ ^ (2 * pStar)) ^ (((n : ℝ) - 1) / (2 * (n : ℝ))) ≤
      C_hi * Real.sqrt (∫ x in ball (0 : E) 1, ‖∇ v x‖ ^ 2) at hhi_v
  rw [hL_eq, hR_eq] at hhi_v
  refine le_of_mul_le_mul_left (hhi_v.trans_eq ?_) (Real.rpow_pos_of_pos hρ _)
  have hpow : ρ ^ (1 - (n : ℝ) / 2) = ρ ^ (1 - ((n : ℝ) - 1) / 2) * ρ ^ (-(1 : ℝ) / 2) := by
    rw [← Real.rpow_add hρ]; congr 1; ring
  rw [hpow]; ring

private theorem l2_le_l1_iteration_step (hn : 2 ≤ n) {C_hi ε₀ δ : ℝ} (hC_hi_pos : 0 < C_hi)
    (hδ_pos : 0 < δ) (h2δ_sq : 2 * δ ^ 2 = ε₀) (h_hi : HigherIntBound n C_hi)
    {f : ℝ → ℝ} (hf_lip : LocallyLipschitz f) (hf_nn : ∀ t, 0 ≤ f t) {u : E → ℝ}
    (hu : IsClassicalStableSolution ⟨ball 0 2, isOpen_ball⟩ f u)
    {z : E} {ρ : ℝ} (hρ : 0 < ρ) (hzr : ball z ρ ⊆ ball (0 : E) 1) :
    ρ ^ (n : ℝ) * (∫ x in ball z (ρ / 2), ‖∇ u x‖ ^ 2) ≤
      ε₀ * ρ ^ (n : ℝ) * (∫ x in ball z ρ, ‖∇ u x‖ ^ 2) +
        2 * (C_hi ^ (n : ℝ) * δ ^ (-(n : ℝ))) ^ 2 * (∫ x in ball (0 : E) 1, ‖∇ u x‖) ^ 2 := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  let pStar : ℝ := (n : ℝ) / ((n : ℝ) - 1)
  let θ : ℝ := (n : ℝ) / ((n : ℝ) + 1); let θ' : ℝ := 1 / ((n : ℝ) + 1)
  let rH : ℝ := ((n : ℝ) + 1) / ((n : ℝ) - 1); let sH : ℝ := ((n : ℝ) + 1) / 2
  have hrH_conj : rH.HolderConjugate sH :=
    { inv_add_inv_eq_inv := by dsimp only [rH, sH]; field_simp; ring
      left_pos := div_pos (by linarith) (by linarith), right_pos := by dsimp only [sH]; linarith }
  let pY : ℝ := ((n : ℝ) + 1) / (n : ℝ); let qY : ℝ := (n : ℝ) + 1
  have hpY_conj : pY.HolderConjugate qY :=
    { inv_add_inv_eq_inv := by dsimp only [pY, qY]; field_simp
      left_pos := div_pos (by linarith) hn_pos, right_pos := by linarith }
  let K : ℝ := C_hi ^ (n : ℝ) * δ ^ (-(n : ℝ)); let B₂ : Opens E := ⟨ball 0 2, isOpen_ball⟩
  have hgu_cont := (contDiffOn_grad hu.contDiffOn (B := B₂)).continuousOn
  have h_sub_1 : IntegrableOn (fun x ↦ ‖∇ u x‖) (ball (0 : E) 1) volume :=
    ((hgu_cont.norm.mono (closedBall_subset_ball (by norm_num : (1 : ℝ) < 2))).integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have hzh2 : ball z (ρ / 2) ⊆ ball (0 : E) 1 := (ball_subset_ball (by linarith)).trans hzr
  have hhi_u := higher_integrability_rescaled hn h_hi hf_lip hf_nn hu hρ hzr
  have hholder : ∫ w in ball z (ρ / 2), ‖∇ u w‖ ^ 2 ≤
      (∫ w in ball z (ρ / 2), ‖∇ u w‖ ^ (2 * pStar)) ^ (1 / rH) *
        (∫ w in ball z (ρ / 2), ‖∇ u w‖) ^ (1 / sH) := by
    have hcl : closedBall z (ρ / 2) ⊆ (B₂ : Set _) :=
      (closure_ball z (half_pos hρ).ne' ▸ closure_minimal (hzh2.trans ball_subset_closedBall)
        isClosed_closedBall).trans (closedBall_subset_ball (by norm_num : (1 : ℝ) < 2))
    have hmul := integral_mul_le_Lp_mul_Lq_of_nonneg hrH_conj
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (memLp_norm_gradient_rpow_ball (α := 2 * θ) (by positivity) (hgu_cont.mono hcl))
      (memLp_norm_gradient_rpow_ball (α := 2 * θ') (by positivity) (hgu_cont.mono hcl))
    have hprod : (fun w ↦ ‖∇ u w‖ ^ (2 * θ) * ‖∇ u w‖ ^ (2 * θ')) = fun w ↦ ‖∇ u w‖ ^ 2 := by
      ext w; rw [← Real.rpow_add' (norm_nonneg _) (by positivity),
        show 2 * θ + 2 * θ' = (2 : ℝ) by dsimp only [θ, θ']; field_simp, Real.rpow_two]
    have hpow1 : (fun w ↦ (‖∇ u w‖ ^ (2 * θ)) ^ rH) = fun w ↦ ‖∇ u w‖ ^ (2 * pStar) := by
      ext w; rw [← Real.rpow_mul (norm_nonneg _)]; congr 1; dsimp only [rH, pStar, θ]; field_simp
    have hpow2 : (fun w ↦ (‖∇ u w‖ ^ (2 * θ')) ^ sH) = fun w ↦ ‖∇ u w‖ := by
      ext w; rw [← Real.rpow_mul (norm_nonneg _),
        show 2 * θ' * sH = 1 by dsimp only [sH, θ']; field_simp, Real.rpow_one]
    simpa only [hprod, hpow1, hpow2] using hmul
  have hA_nn : 0 ≤ ∫ w in ball z (ρ / 2), ‖∇ u w‖ ^ (2 * pStar) :=
    setIntegral_nonneg measurableSet_ball fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hB_nn : 0 ≤ ∫ w in ball z (ρ / 2), ‖∇ u w‖ :=
    setIntegral_nonneg measurableSet_ball fun _ _ ↦ norm_nonneg _
  let J₂ := Real.sqrt (∫ w in ball z ρ, ‖∇ u w‖ ^ 2); let J₁ := ∫ w in ball (0 : E) 1, ‖∇ u w‖
  have hJ₂_nn : 0 ≤ J₂ := Real.sqrt_nonneg _
  have hJ₁_nn : 0 ≤ J₁ := setIntegral_nonneg measurableSet_ball fun _ _ ↦ norm_nonneg _
  have hcomb1 : Real.sqrt (∫ w in ball z (ρ / 2), ‖∇ u w‖ ^ 2) ≤
      (C_hi ^ θ * ρ ^ (-(θ / 2)) * J₂ ^ θ) * J₁ ^ θ' := by
    have hsqrt_holder : Real.sqrt (∫ w in ball z (ρ / 2), ‖∇ u w‖ ^ 2) ≤
        ((∫ w in ball z (ρ / 2), ‖∇ u w‖ ^ (2 * pStar)) ^ (((n : ℝ) - 1) / (2 * (n : ℝ)))) ^ θ *
          (∫ w in ball z (ρ / 2), ‖∇ u w‖) ^ θ' := by
      refine (Real.sqrt_le_sqrt hholder).trans_eq ?_
      rw [Real.sqrt_mul (Real.rpow_nonneg hA_nn _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        ← Real.rpow_mul hA_nn, ← Real.rpow_mul hB_nn,
        show 1 / rH * (1 / 2 : ℝ) = ((n : ℝ) - 1) / (2 * (n : ℝ)) * θ by
          dsimp only [rH, θ]; field_simp,
        show 1 / sH * (1 / 2 : ℝ) = θ' by dsimp only [sH, θ']; field_simp, Real.rpow_mul hA_nn]
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hA_nn _) hhi_u (by positivity : 0 ≤ θ)
    have h2 := Real.rpow_le_rpow hB_nn (setIntegral_mono_set h_sub_1
      (ae_of_all _ fun _ ↦ norm_nonneg _) (Eventually.of_forall hzh2)) (by positivity : 0 ≤ θ')
    refine hsqrt_holder.trans ((mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq ?_)
    rw [Real.mul_rpow (by positivity) hJ₂_nn, Real.mul_rpow hC_hi_pos.le (by positivity),
      ← Real.rpow_mul hρ.le, show (-(1 : ℝ) / 2) * θ = -(θ / 2) by ring]
  let aY : ℝ := δ ^ θ * J₂ ^ θ; let bY : ℝ := C_hi ^ θ * δ ^ (-θ) * ρ ^ (-(θ / 2)) * J₁ ^ θ'
  have haY_pow : aY ^ pY = δ * J₂ := by
    dsimp only [aY, pY, θ]
    rw [Real.mul_rpow (Real.rpow_nonneg hδ_pos.le _) (Real.rpow_nonneg hJ₂_nn _),
      ← Real.rpow_mul hδ_pos.le, ← Real.rpow_mul hJ₂_nn,
      show ((n : ℝ) / ((n : ℝ) + 1)) * (((n : ℝ) + 1) / (n : ℝ)) = 1 by field_simp,
      Real.rpow_one, Real.rpow_one]
  have hbY_pow : bY ^ qY = K * ρ ^ (-(n : ℝ) / 2) * J₁ := by
    dsimp only [bY, qY, K, θ, θ']
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hJ₁_nn _),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hρ.le _),
      Real.mul_rpow (Real.rpow_nonneg hC_hi_pos.le _) (Real.rpow_nonneg hδ_pos.le _),
      ← Real.rpow_mul hC_hi_pos.le, ← Real.rpow_mul hδ_pos.le, ← Real.rpow_mul hρ.le,
      ← Real.rpow_mul hJ₁_nn, show ((n : ℝ) / ((n : ℝ) + 1)) * ((n : ℝ) + 1) = n by field_simp,
      show (-((n : ℝ) / ((n : ℝ) + 1))) * ((n : ℝ) + 1) = -(n : ℝ) by field_simp,
      show (-((n : ℝ) / ((n : ℝ) + 1) / 2)) * ((n : ℝ) + 1) = -(n : ℝ) / 2 by field_simp,
      show (1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) = 1 by field_simp, Real.rpow_one]
  have hsqrt_le_sum : Real.sqrt (∫ w in ball z (ρ / 2), ‖∇ u w‖ ^ 2) ≤
      δ * J₂ + K * ρ ^ (-(n : ℝ) / 2) * J₁ := by
    have hδc : δ ^ θ * δ ^ (-θ) = 1 := by
      rw [← Real.rpow_add hδ_pos, add_neg_cancel, Real.rpow_zero]
    have hab : (C_hi ^ θ * ρ ^ (-(θ / 2)) * J₂ ^ θ) * J₁ ^ θ' = aY * bY :=
      (by rw [hδc, one_mul] : _ = (δ ^ θ * δ ^ (-θ)) * _).trans (by dsimp only [aY, bY]; ring)
    calc Real.sqrt (∫ w in ball z (ρ / 2), ‖∇ u w‖ ^ 2) ≤ aY * bY := hcomb1.trans_eq hab
      _ ≤ aY ^ pY / pY + bY ^ qY / qY :=
          Real.young_inequality_of_nonneg (by positivity) (by positivity) hpY_conj
      _ ≤ aY ^ pY + bY ^ qY := add_le_add
          (div_le_self (Real.rpow_nonneg (by positivity) _) ((one_le_div hn_pos).2 (by linarith)))
          (div_le_self (Real.rpow_nonneg (by positivity) _) (by linarith))
      _ = δ * J₂ + K * ρ ^ (-(n : ℝ) / 2) * J₁ := by rw [haY_pow, hbY_pow]
  have hsq_step : ∫ w in ball z (ρ / 2), ‖∇ u w‖ ^ 2 ≤
      2 * (δ * J₂) ^ 2 + 2 * (K * ρ ^ (-(n : ℝ) / 2) * J₁) ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le_sum 2
    rw [Real.sq_sqrt (setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _)] at hsq
    nlinarith [sq_nonneg (δ * J₂ - K * ρ ^ (-(n : ℝ) / 2) * J₁)]
  have hρ_cancel : ρ ^ (n : ℝ) * (ρ ^ (-(n : ℝ) / 2)) ^ 2 = 1 := by
    rw [← Real.rpow_natCast (ρ ^ _) 2, ← Real.rpow_mul hρ.le, Nat.cast_ofNat, ← Real.rpow_add hρ,
      show (n : ℝ) + -(n : ℝ) / 2 * 2 = 0 by ring, Real.rpow_zero]
  calc ρ ^ (n : ℝ) * ∫ w in ball z (ρ / 2), ‖∇ u w‖ ^ 2
      ≤ ρ ^ (n : ℝ) * (2 * (δ * J₂) ^ 2 + 2 * (K * ρ ^ (-(n : ℝ) / 2) * J₁) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq_step (Real.rpow_nonneg hρ.le _)
    _ = (2 * δ ^ 2) * ρ ^ (n : ℝ) * J₂ ^ 2 +
          2 * K ^ 2 * (ρ ^ (n : ℝ) * (ρ ^ (-(n : ℝ) / 2)) ^ 2) * J₁ ^ 2 := by ring
    _ = ε₀ * ρ ^ (n : ℝ) * (∫ w in ball z ρ, ‖∇ u w‖ ^ 2) + 2 * K ^ 2 * J₁ ^ 2 := by
        rw [h2δ_sq, Real.sq_sqrt (setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _),
          hρ_cancel, mul_one]

private theorem exists_l2_le_l1_gradient_unit_ball (hn : 2 ≤ n) :
    ∃ C > 0, ∀ (f : ℝ → ℝ), LocallyLipschitz f → (∀ t, 0 ≤ f t) → ∀ (u : E → ℝ),
      IsClassicalStableSolution ⟨ball 0 2, isOpen_ball⟩ f u →
      Real.sqrt (∫ x in ball (0 : E) (1 / 2), ‖∇ u x‖ ^ 2) ≤
        C * ∫ x in ball (0 : E) 1, ‖∇ u x‖ := by
  obtain ⟨C_hi, hC_hi_pos, h_hi⟩ := exists_higher_integrability_gradient_ball hn
  obtain ⟨ε₀, hε₀_pos, C_sim, hC_sim_pos, h_sim⟩ :=
    simon_covering_lemma (n := n) (β := (n : ℝ)) (Nat.cast_nonneg n)
  let δ : ℝ := Real.sqrt (ε₀ / 2); have hδ_pos : 0 < δ := Real.sqrt_pos.2 (by positivity)
  have h2δ_sq : 2 * δ ^ 2 = ε₀ := by rw [Real.sq_sqrt (by positivity)]; ring
  let K : ℝ := C_hi ^ (n : ℝ) * δ ^ (-(n : ℝ))
  refine ⟨Real.sqrt (C_sim * (2 * K ^ 2)), Real.sqrt_pos.2 (by positivity),
    fun f hf_lip hf_nn u hu ↦ ?_⟩
  let B₂ : Opens E := ⟨ball 0 2, isOpen_ball⟩
  have hgu_cont := (contDiffOn_grad hu.contDiffOn (B := B₂)).continuousOn
  have h_sub_2 : ∀ s ⊆ ball (0 : E) 1, IntegrableOn (fun x ↦ ‖∇ u x‖ ^ 2) s volume := fun _ hs ↦
    (((hgu_cont.norm.pow 2).mono (closedBall_subset_ball
      (by norm_num : (1 : ℝ) < 2))).integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set (hs.trans ball_subset_closedBall)
  let S : Set E → ℝ := fun B ↦ ∫ x in B, ‖∇ u x‖ ^ 2
  have hS_simon := h_sim S
    (fun y ρ _ _ ↦ setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _)
    (fun y₁ y₂ ρ₁ ρ₂ _ _ h12 h2 ↦ setIntegral_mono_set (h_sub_2 _ h2)
      (ae_of_all _ fun _ ↦ sq_nonneg _) (Eventually.of_forall h12))
    (fun m y ρ ys ρs _ _ _ hsub hcov ↦
      (setIntegral_mono_set
        (by simpa using (integrableOn_finset_iUnion (s := Finset.univ)
          (t := fun i ↦ ball (ys i) (ρs i))).2 fun i _ ↦ h_sub_2 _ (hsub i))
        (ae_of_all _ fun _ ↦ sq_nonneg _) (Eventually.of_forall hcov)).trans
        (setIntegral_iUnion_fin_le (fun _ ↦ sq_nonneg _) (fun _ ↦ measurableSet_ball)
          fun i ↦ h_sub_2 _ (hsub i)))
    hε₀_pos.le (le_refl ε₀) (mul_nonneg (by positivity) (sq_nonneg _))
    (fun z ρ hρ hzr ↦ l2_le_l1_iteration_step hn hC_hi_pos hδ_pos h2δ_sq
      h_hi hf_lip hf_nn hu hρ hzr)
  have hsqrt := Real.sqrt_le_sqrt hS_simon
  rwa [Real.sqrt_mul hC_sim_pos.le, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (setIntegral_nonneg measurableSet_ball fun _ _ ↦ norm_nonneg _),
    ← mul_assoc, ← Real.sqrt_mul hC_sim_pos.le] at hsqrt

/-- **Scale-invariant $L^2$-to-$L^1$ gradient bound** (Cabré–Figalli–Ros-Oton–Serra): for every
`n ≥ 1`, there exists a dimensional constant `C > 0` such that every classical stable solution `u`
to `-Δ u = f(u)` on `ball y (2 * t)` with nonnegative locally Lipschitz nonlinearity `f` satisfies
`(∫_{ball y (t/2)} ‖∇ u‖²)^{1/2} ≤ C t^{-n/2} ∫_{ball y t} ‖∇ u‖`. -/
theorem exists_l2_le_l1_gradient_ball_of_isClassicalStableSolution {n : ℕ} (hn : 1 ≤ n) :
    ∃ C > 0, ∀ (f : ℝ → ℝ), LocallyLipschitz f → (∀ t, 0 ≤ f t) →
      ∀ (y : EuclideanSpace ℝ (Fin n)) (t : ℝ), 0 < t →
      ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ),
        IsClassicalStableSolution ⟨ball y (2 * t), isOpen_ball⟩ f u →
        Real.sqrt (∫ x in ball y (t / 2), ‖∇ u x‖ ^ 2) ≤
          C * t ^ (-(n : ℝ) / 2) * ∫ x in ball y t, ‖∇ u x‖ := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simpa only [Nat.cast_one] using exists_l2_le_l1_gradient_ball_one
  obtain ⟨C, hC_pos, hunit⟩ := exists_l2_le_l1_gradient_unit_ball hn2
  refine ⟨C, hC_pos, fun f hf_lip hf_nn y t ht u hu ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u (t • x + y)
  have hv_bound := hunit (fun s ↦ t ^ 2 * f s) (locallyLipschitz_const_mul (sq_nonneg t) hf_lip)
    (fun s ↦ mul_nonneg (sq_nonneg t) (hf_nn s)) v (hu.comp_add_smul_two ht)
  have hlhs_v := setIntegral_norm_gradient_rpow_scale y (R := 1 / 2) (p := 2) ht (by
    rw [show t * (1 / 2) = t / 2 by ring]
    exact (hu.contDiffOn.of_le (by norm_num)).mono (ball_subset_ball (by linarith)))
  have hrhs_v := setIntegral_norm_gradient_rpow_scale y (R := 1) (p := 1) ht (by
    rw [mul_one]; exact (hu.contDiffOn.of_le (by norm_num)).mono (ball_subset_ball (by linarith)))
  simp only [Real.rpow_two, Real.rpow_one, show t * (1 / 2) = t / 2 by ring,
    mul_one] at hlhs_v hrhs_v
  change Real.sqrt (∫ x in ball 0 (1 / 2), ‖∇ v x‖ ^ 2) ≤ C * ∫ x in ball 0 1, ‖∇ v x‖ at hv_bound
  rw [hlhs_v, hrhs_v, Real.sqrt_mul (Real.rpow_nonneg ht.le _), Real.sqrt_eq_rpow,
    ← Real.rpow_mul ht.le] at hv_bound
  refine le_of_mul_le_mul_left (hv_bound.trans_eq ?_) (Real.rpow_pos_of_pos ht _)
  have hpow : t ^ (1 - (n : ℝ)) = t ^ ((2 - (n : ℝ)) * (1 / 2)) * t ^ (-(n : ℝ) / 2) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  rw [hpow]; ring
end L2ToL1

/-! ### Section 5: Non-Vacuity Witness -/
section Witness

/-- Non-vacuity witness for `exists_l2_le_l1_gradient_ball_of_isClassicalStableSolution`: for
`n ≥ 1`, `u(x) = -‖x‖²` is a classical stable solution to `-Δ u = 2n` on `ball 0 2` with strictly
positive `L²` and `L¹` gradient integrals satisfying the scale-invariant bound. -/
theorem gradientBounds_witness_neg_norm_sq {n : ℕ} (hn : 1 ≤ n) :
    ∃ C > 0,
      0 < Real.sqrt (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
        ‖∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ -‖y‖ ^ 2) x‖ ^ 2) ∧
      0 < ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ -‖y‖ ^ 2) x‖ ∧
      Real.sqrt (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
        ‖∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ -‖y‖ ^ 2) x‖ ^ 2) ≤
        C * (1 : ℝ) ^ (-(n : ℝ) / 2) *
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
            ‖∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ -‖y‖ ^ 2) x‖ := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨C, hC_pos, hbound⟩ := exists_l2_le_l1_gradient_ball_of_isClassicalStableSolution hn
  let u : E → ℝ := fun y ↦ -‖y‖ ^ 2
  have hu : IsClassicalStableSolution ⟨ball (0 : E) (2 * 1), isOpen_ball⟩
      (fun _ ↦ 2 * (n : ℝ)) u := isClassicalStableSolution_neg_norm_sq _
  have hgrad : ∀ y : E, ‖∇ u y‖ = 2 * ‖y‖ := fun y ↦ by
    have h := TauCeti.gradient_mul_norm_sq_add (E := E) (-2 : ℝ) 0 y
    rw [show (fun z : E ↦ (-2 : ℝ) / 2 * ‖z‖ ^ 2 + 0) = u by ext z; dsimp only [u]; ring] at h
    rw [h, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos zero_lt_two]
  let x₀ : E := (1 / 4 : ℝ) • EuclideanSpace.basisFun (Fin n) ℝ ⟨0, hn⟩
  have hx₀_norm : ‖x₀‖ = 1 / 4 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num),
      (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.norm_eq_one ⟨0, hn⟩, mul_one]
  have hpos : ∀ {g : E → ℝ}, Continuous g → (∀ x, 0 ≤ g x) → 0 < g x₀ →
      ∀ r : ℝ, 1 / 2 ≤ r → 0 < ∫ x in ball (0 : E) r, g x := fun hc hnn hx₀ r hr ↦ by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hnn)
      ((hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
        ball_subset_closedBall)]
    exact (hc.isOpen_support.inter isOpen_ball).measure_pos volume
      ⟨x₀, Function.mem_support.2 hx₀.ne', by rw [mem_ball_zero_iff, hx₀_norm]; linarith⟩
  have hpos_l2 : 0 < ∫ x in ball (0 : E) (1 / 2), ‖∇ u x‖ ^ 2 :=
    hpos (by simp_rw [hgrad]; exact (continuous_const.mul continuous_norm).pow 2)
      (fun _ ↦ sq_nonneg _) (by rw [hgrad, hx₀_norm]; norm_num) (1 / 2) le_rfl
  have hpos_l1 : 0 < ∫ x in ball (0 : E) 1, ‖∇ u x‖ :=
    hpos (by simp_rw [hgrad]; exact continuous_const.mul continuous_norm)
      (fun _ ↦ norm_nonneg _) (by rw [hgrad, hx₀_norm]; norm_num) 1 (by norm_num)
  refine ⟨C, hC_pos, Real.sqrt_pos.2 hpos_l2, hpos_l1, ?_⟩
  simpa only [one_div, mul_one] using hbound (fun _ ↦ 2 * (n : ℝ)) (LocallyLipschitz.const _)
    (fun _ ↦ by positivity) 0 1 zero_lt_one u hu
end Witness

end TauCeti.PDE
