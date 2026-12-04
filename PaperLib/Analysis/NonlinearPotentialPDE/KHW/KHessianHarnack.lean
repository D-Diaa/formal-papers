/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianMass
import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KrylovHarnack
import TauCeti.Analysis.PDE.MaximumPrinciple.ContactSet
import TauCeti.Analysis.Calculus.Morse.Linearization

/-!
# Local Maximum Principle and Oscillation Contraction

Establishes the $L^\infty$–$L^1$ local maximum principle (via the Aleksandrov contact-set estimate
and a `rpow`-free Giaquinta iteration) and two-sided oscillation contraction for smooth
almost-$k$-harmonic functions $h \in C^3(\mathbb{R}^N)$ satisfying
$D^2 h \in \overline{\Gamma}_k$ and $D^2 h - \delta_h I \notin \Gamma_k$ on a ball.

## Main declarations

* `TauCeti.PDE.sup_neg_le_avg_of_almostKHarmonic`
* `TauCeti.PDE.osc_contract_of_almostKHarmonic`
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Gradient Matrix Matrix.Norms.Operator NNReal RealInnerProductSpace

namespace TauCeti.PDE

/-! ### 1. Private Helpers -/

section Helpers

variable {N : ℕ}

private lemma volume_real_ball (x₀ : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.ball x₀ r) =
      r ^ N * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
  rw [Measure.real, Measure.addHaar_ball_of_pos volume x₀ hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  rfl

private lemma volume_real_ball_pos (x₀ : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 < r) :
    0 < volume.real (Metric.ball x₀ r) :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ hr).ne' measure_ball_lt_top.ne

private lemma isHermitian_smul_one_h (t : ℝ) :
    (t • (1 : Matrix (Fin N) (Fin N) ℝ)).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    star_trivial, eq_comm]

private lemma contDiff_norm_sq_sub_h (n : WithTop ℕ∞) (x₀ : EuclideanSpace ℝ (Fin N)) :
    ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x - x₀‖ ^ 2) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x - x₀‖ ^ 2) =
      fun x ↦ ∑ i : Fin N, (EuclideanSpace.proj (𝕜 := ℝ) i (x - x₀)) ^ 2 := by
    ext x
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  rw [heq]
  exact ContDiff.sum fun i _ ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (contDiff_id.sub contDiff_const)).pow 2

private lemma hessianMatrix_norm_sq_sub_h (x₀ x : EuclideanSpace ℝ (Fin N)) :
    euclidHessian (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y - x₀‖ ^ 2) x = (2 : ℝ) • 1 := by
  have h1 := hessianMatrix_comp_norm_sq (g := id) x₀ x contDiff_id.contDiffAt
  have hd1 : deriv (id : ℝ → ℝ) = fun _ ↦ 1 := funext fun s ↦ by
    simp
  have hd2 : deriv (deriv (id : ℝ → ℝ)) (‖x - x₀‖ ^ 2) = 0 := by rw [hd1, deriv_const]
  rw [hd2, hd1] at h1
  simpa [mul_zero, zero_smul, add_zero, mul_one] using h1

private lemma det_hessianOperator_eq_det_hessianMatrix {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {y : EuclideanSpace ℝ (Fin N)} (hu : ContDiffAt ℝ 2 u y) :
    (hessianOperator u y).det = (euclidHessian u y).det := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  rw [b.det_hessianOperator u y]
  have hmat : (Matrix.of fun i j : Fin N ↦
      fderiv ℝ (fderiv ℝ u) y (b j) (b i)) = (euclidHessian u y)ᵀ := by
    ext i j
    simp only [Matrix.of_apply, Matrix.transpose_apply, b, EuclideanSpace.basisFun_apply]
    exact (hessianMatrix_apply_eq_fderiv_fderiv hu j i).symm
  rw [hmat, Matrix.det_transpose]

private lemma det_nonneg_of_posSemidef {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.IsHermitian)
    (hpsd : ∀ ξ : Fin N → ℝ, 0 ≤ ξ ⬝ᵥ (H *ᵥ ξ)) : 0 ≤ H.det := by
  rw [hH.det_eq_prod_eigenvalues]
  refine Finset.prod_nonneg fun i _ ↦ ?_
  have heig : hH.eigenvalues i =
      (hH.eigenvectorBasis i).ofLp ⬝ᵥ (H *ᵥ (hH.eigenvectorBasis i).ofLp) := by
    simpa [RCLike.re_to_real, star_trivial] using hH.eigenvalues_eq i
  rw [heig]
  exact hpsd _

private lemma continuous_kHessianOp_h {j : ℕ} {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : ContDiff ℝ 2 v) : Continuous (fun x ↦ kHessianOp j v x) := by
  have heq : (fun x ↦ kHessianOp j v x) = fun x ↦ elemSymmMatrix j (euclidHessian v x) :=
    funext fun x ↦ kHessianOp_def j v x
  rw [heq]
  have hhess : Continuous (euclidHessian v) :=
    continuousOn_univ.mp
      (contDiffOn_hessianMatrix (n := 0) isOpen_univ hv.contDiffOn).continuousOn
  exact (contDiff_elemSymmMatrix (N := N) (r := (0 : WithTop ℕ∞)) j).continuous.comp hhess

private lemma integrable_finset_sum_h {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_h {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hsum_eq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    have hint_s : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_h s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [hsum_eq, integral_add (hf a (Finset.mem_insert_self a s)) hint_s,
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma geom_sum_half_le_two (m : ℕ) :
    ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ i ≤ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsum : ∑ i ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ i = 2 - (1 / 2 : ℝ) ^ m * 2 +
        (1 / 2 : ℝ) ^ m := by
      clear ih
      induction m with
      | zero => norm_num
      | succ k ihk =>
        rw [Finset.sum_range_succ, ihk]; ring
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
    linarith only [hsum, hnn]

private def ballSup (g : EuclideanSpace ℝ (Fin N) → ℝ) (x₀ : EuclideanSpace ℝ (Fin N))
    (t : ℝ) : ℝ :=
  sSup (g '' Metric.closedBall x₀ t)

private def ballInf (g : EuclideanSpace ℝ (Fin N) → ℝ) (x₀ : EuclideanSpace ℝ (Fin N))
    (t : ℝ) : ℝ :=
  sInf (g '' Metric.closedBall x₀ t)

private def ballOsc (g : EuclideanSpace ℝ (Fin N) → ℝ) (x₀ : EuclideanSpace ℝ (Fin N))
    (t : ℝ) : ℝ :=
  ballSup g x₀ t - ballInf g x₀ t

private lemma le_ballSup {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg : Continuous g)
    {x₀ x : EuclideanSpace ℝ (Fin N)} {t : ℝ} (hx : x ∈ Metric.closedBall x₀ t) :
    g x ≤ ballSup g x₀ t :=
  le_csSup ((isCompact_closedBall x₀ t).image hg).bddAbove ⟨x, hx, rfl⟩

private lemma ballSup_le {g : EuclideanSpace ℝ (Fin N) → ℝ} {x₀ : EuclideanSpace ℝ (Fin N)}
    {t B : ℝ} (ht : 0 ≤ t) (hB : ∀ x ∈ Metric.closedBall x₀ t, g x ≤ B) :
    ballSup g x₀ t ≤ B :=
  csSup_le ((Metric.nonempty_closedBall.mpr ht).image g) fun _ ⟨x, hx, heq⟩ ↦ heq ▸ hB x hx

private lemma exists_eq_ballSup {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg : Continuous g)
    {x₀ : EuclideanSpace ℝ (Fin N)} {t : ℝ} (ht : 0 ≤ t) :
    ∃ z ∈ Metric.closedBall x₀ t, g z = ballSup g x₀ t := by
  obtain ⟨z, hz, hmax⟩ := (isCompact_closedBall x₀ t).exists_isMaxOn
    (Metric.nonempty_closedBall.mpr ht) hg.continuousOn
  refine ⟨z, hz, le_antisymm (le_ballSup hg hz) (ballSup_le ht fun x hx ↦ hmax hx)⟩

private lemma ballSup_mono {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg : Continuous g)
    {x₀ : EuclideanSpace ℝ (Fin N)} {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂) :
    ballSup g x₀ t₁ ≤ ballSup g x₀ t₂ :=
  ballSup_le ht₁ fun _ hx ↦ le_ballSup hg (Metric.closedBall_subset_closedBall h12 hx)

private lemma ballInf_le {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg : Continuous g)
    {x₀ x : EuclideanSpace ℝ (Fin N)} {t : ℝ} (hx : x ∈ Metric.closedBall x₀ t) :
    ballInf g x₀ t ≤ g x :=
  csInf_le ((isCompact_closedBall x₀ t).image hg).bddBelow ⟨x, hx, rfl⟩

private lemma le_ballInf {g : EuclideanSpace ℝ (Fin N) → ℝ} {x₀ : EuclideanSpace ℝ (Fin N)}
    {t B : ℝ} (ht : 0 ≤ t) (hB : ∀ x ∈ Metric.closedBall x₀ t, B ≤ g x) :
    B ≤ ballInf g x₀ t :=
  le_csInf ((Metric.nonempty_closedBall.mpr ht).image g) fun _ ⟨x, hx, heq⟩ ↦ heq ▸ hB x hx

private lemma exists_eq_ballInf {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg : Continuous g)
    {x₀ : EuclideanSpace ℝ (Fin N)} {t : ℝ} (ht : 0 ≤ t) :
    ∃ z ∈ Metric.closedBall x₀ t, g z = ballInf g x₀ t := by
  obtain ⟨z, hz, hmin⟩ := (isCompact_closedBall x₀ t).exists_isMinOn
    (Metric.nonempty_closedBall.mpr ht) hg.continuousOn
  refine ⟨z, hz, le_antisymm (le_ballInf ht fun x hx ↦ hmin hx) (ballInf_le hg hz)⟩

private lemma ballInf_anti {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg : Continuous g)
    {x₀ : EuclideanSpace ℝ (Fin N)} {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂) :
    ballInf g x₀ t₂ ≤ ballInf g x₀ t₁ :=
  le_ballInf ht₁ fun _ hx ↦ ballInf_le hg (Metric.closedBall_subset_closedBall h12 hx)


end Helpers

/-! ### 4. Local Maximum Principle ($L^\infty$–$L^1$) -/

section LocalMaxPrinciple

variable {N : ℕ}

private lemma diam_ball_pos (hN : 1 ≤ N) (z : EuclideanSpace ℝ (Fin N)) {d : ℝ} (hd : 0 < d) :
    0 < Metric.diam (Metric.ball z d) := by
  let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, hN⟩ 1
  have he₀ : ‖e₀‖ = 1 := by
    dsimp only [e₀, EuclideanSpace.single]; rw [PiLp.norm_single, norm_one]
  have h1 : z ∈ Metric.ball z d := Metric.mem_ball_self hd
  have h2 : z + (d / 2) • e₀ ∈ Metric.ball z d := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (half_pos hd).le, he₀, mul_one]
    linarith
  have hd_ge := Metric.dist_le_diam_of_mem Metric.isBounded_ball h2 h1
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (half_pos hd).le,
    he₀, mul_one] at hd_ge
  linarith

private lemma abp_contact_pointwise_bound {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {x₀ z : EuclideanSpace ℝ (Fin N)} {ρ R d r δ_h M_s M_R : ℝ}
    (hd : 0 < d) (hδh : 0 ≤ δ_h) (hd_def : d = (R - ρ) / 2)
    (hz : z ∈ Metric.closedBall x₀ ρ) (hR_lt : R < 2 * r)
    (hMs_gt : d ^ 2 * δ_h < M_s) (hMs_le : M_s ≤ M_R)
    {h : EuclideanSpace ℝ (Fin N) → ℝ} (hh_cd : ContDiff ℝ 3 h)
    (hh_adm : ∀ x ∈ Metric.ball x₀ (2 * r), IsKAdmissibleMatrix k (euclidHessian h x))
    (hh_not : ∀ x ∈ Metric.ball x₀ (2 * r),
      ¬ IsStrictKAdmKW k (euclidHessian h x - δ_h • 1)) :
    let F : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ (-h x) - (M_s / d ^ 2) * ‖x - z‖ ^ 2
    ∀ y ∈ upperContactSet F (Metric.ball z d),
      |(hessianOperator F y).det| ≤
        (((2 : ℝ) ^ N + 2) * (3 * M_R / d ^ 2)) ^ (N - k + 1) *
          ∑ j ∈ Finset.range k,
            (Nat.choose (N - j) (k - 1 - j) : ℝ) * (2 * M_R / d ^ 2) ^ (k - 1 - j) *
              kHessianOp j h y := by
  intro F y hy
  have hMs_pos : 0 < M_s := lt_of_le_of_lt (mul_nonneg (sq_nonneg d) hδh) hMs_gt
  have hMR_pos : 0 < M_R := lt_of_lt_of_le hMs_pos hMs_le
  have hy_bd : y ∈ Metric.ball z d := upperContactSet_subset hy
  have hy_2r : y ∈ Metric.ball x₀ (2 * r) := by
    rw [Metric.mem_ball]
    have h1 : dist y z < d := Metric.mem_ball.mp hy_bd
    have h2 : dist z x₀ ≤ ρ := Metric.mem_closedBall.mp hz
    have h3 := dist_triangle y z x₀
    have hs_lt : ρ + d < 2 * r := by linarith only [hd_def, hR_lt, hd]
    linarith only [h1, h2, h3, hs_lt]
  have hh2 : ContDiff ℝ 2 h := hh_cd.of_le (by norm_num)
  have hF_cd2 : ContDiff ℝ 2 F :=
    hh2.neg.sub (contDiff_const.mul (contDiff_norm_sq_sub_h 2 z))
  set t : ℝ := 2 * M_s / d ^ 2
  have ht_pos : 0 < t := by positivity
  have hF_hess : euclidHessian F y = -(euclidHessian h y + t • 1) := by
    have hneg : euclidHessian (fun x ↦ -h x) y = -euclidHessian h y := by
      have heq : (fun x ↦ -h x) = fun x ↦ (-1 : ℝ) * h x := funext fun x ↦ by ring
      rw [heq, hessianMatrix_const_mul_of_contDiffAt (-1) hh2.contDiffAt]; simp
    have hq : euclidHessian (fun x ↦ (M_s / d ^ 2) * ‖x - z‖ ^ 2) y = t • 1 := by
      rw [hessianMatrix_const_mul_of_contDiffAt (M_s / d ^ 2)
        (contDiff_norm_sq_sub_h 2 z).contDiffAt, hessianMatrix_norm_sq_sub_h z y, smul_smul]
      congr 1; dsimp only [t]; ring
    have hsub : euclidHessian F y =
        euclidHessian (fun x ↦ -h x) y -
          euclidHessian (fun x ↦ (M_s / d ^ 2) * ‖x - z‖ ^ 2) y :=
      hessianMatrix_sub_of_contDiffAt (x := y) hh2.neg.contDiffAt
        (contDiff_const.mul (contDiff_norm_sq_sub_h 2 z)).contDiffAt
    rw [hsub, hneg, hq]
    ext i j; simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply]; ring
  set H : Matrix (Fin N) (Fin N) ℝ := euclidHessian h y + t • 1
  have hH_herm : H.IsHermitian :=
    (hessianMatrix_isHermitian_of_contDiffAt hh2.contDiffAt).add (isHermitian_smul_one_h t)
  have hH_psd : ∀ ξ : Fin N → ℝ, 0 ≤ ξ ⬝ᵥ (H *ᵥ ξ) := fun ξ ↦ by
    let w : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 ξ
    have hnp := fderiv_fderiv_self_nonpos_of_mem_upperContactSet Metric.isOpen_ball
      hF_cd2.contDiffOn hy w
    rw [fderiv_fderiv_eq_dotProduct_hessianMatrix hF_cd2.contDiffAt w w, hF_hess] at hnp
    rw [Matrix.neg_mulVec, dotProduct_neg] at hnp
    linarith
  have hdet_nn : 0 ≤ H.det := det_nonneg_of_posSemidef hH_herm hH_psd
  have habs_det : |(hessianOperator F y).det| = H.det := by
    rw [det_hessianOperator_eq_det_hessianMatrix hF_cd2.contDiffAt, hF_hess, Matrix.det_neg,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hdet_nn]
  rw [habs_det]
  set A : ℝ := t + δ_h
  have hA_pos : 0 < A := by dsimp only [A]; linarith only [ht_pos, hδh]
  have hA_le : A ≤ 3 * M_R / d ^ 2 := by
    have hδ_lt : δ_h < M_s / d ^ 2 := by
      rw [lt_div_iff₀ (sq_pos_of_pos hd)]; linarith only [hMs_gt]
    have hMR_div : M_s / d ^ 2 ≤ M_R / d ^ 2 := div_le_div_of_nonneg_right hMs_le (sq_nonneg d)
    have ht_eq : t = 2 * (M_s / d ^ 2) := by dsimp only [t]; ring
    have hrhs_eq : 3 * M_R / d ^ 2 = 3 * (M_R / d ^ 2) := by ring
    dsimp only [A]; linarith only [hδ_lt, hMR_div, ht_eq, hrhs_eq]
  have hHA : H - A • 1 = euclidHessian h y - δ_h • 1 := by
    dsimp only [H, A]; ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  have hnot : ¬ IsStrictKAdmKW k (H - A • 1) := by
    rw [hHA]; exact hh_not y hy_2r
  have hdet_bd := det_le_pow_mul_elemSymmMatrix_pred hk1 hkN hH_herm hH_psd hA_pos hnot
  have hpow_le : (((2 : ℝ) ^ N + 2) * A) ^ (N - k + 1) ≤
      (((2 : ℝ) ^ N + 2) * (3 * M_R / d ^ 2)) ^ (N - k + 1) :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hA_le (by positivity)) _
  have hSk_eq : elemSymmMatrix (k - 1) H =
      ∑ j ∈ Finset.range k,
        (Nat.choose (N - j) (k - 1 - j) : ℝ) * t ^ (k - 1 - j) * kHessianOp j h y := by
    dsimp only [H]
    rw [kw_elemSymm_add_smul_one (by omega : k - 1 ≤ N) (euclidHessian h y) t]
    have hrg : k - 1 + 1 = k := by omega
    rw [hrg]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [kHessianOp_def]
  have hSk_nn : 0 ≤ elemSymmMatrix (k - 1) H := by
    rw [hSk_eq]
    refine Finset.sum_nonneg fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.mp hj
    have hSj_nn : 0 ≤ kHessianOp j h y := by
      by_cases hj0 : j = 0
      · subst hj0; simp
      · rw [kHessianOp_def]
        exact ((isKAdmissibleMatrix_iff k _).mp (hh_adm y hy_2r)).2 j (by omega) hjk.le
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht_pos.le _)) hSj_nn
  have hSk_le : elemSymmMatrix (k - 1) H ≤
      ∑ j ∈ Finset.range k,
        (Nat.choose (N - j) (k - 1 - j) : ℝ) * (2 * M_R / d ^ 2) ^ (k - 1 - j) *
          kHessianOp j h y := by
    rw [hSk_eq]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.mp hj
    have hSj_nn : 0 ≤ kHessianOp j h y := by
      by_cases hj0 : j = 0
      · subst hj0; simp
      · rw [kHessianOp_def]
        exact ((isKAdmissibleMatrix_iff k _).mp (hh_adm y hy_2r)).2 j (by omega) hjk.le
    have ht_le : t ≤ 2 * M_R / d ^ 2 :=
      div_le_div_of_nonneg_right (by linarith only [hMs_le]) (sq_nonneg d)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht_pos.le ht_le _) (Nat.cast_nonneg _)) hSj_nn
  exact hdet_bd.trans (mul_le_mul hpow_le hSk_le hSk_nn (by positivity))

private lemma abp_contact_step (N k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {r ρ R δ_h : ℝ},
        0 < r → r ≤ ρ → ρ < R → R < 2 * r → 0 ≤ δ_h →
        ∀ {h : EuclideanSpace ℝ (Fin N) → ℝ}, ContDiff ℝ 3 h →
          (∀ x ∈ Metric.ball x₀ (2 * r), IsKAdmissibleMatrix k (euclidHessian h x)) →
          (∀ x ∈ Metric.ball x₀ (2 * r),
            ¬ IsStrictKAdmKW k (euclidHessian h x - δ_h • 1)) →
          (∀ x ∈ Metric.closedBall x₀ (2 * r), h x ≤ 0) →
          ∀ z ∈ Metric.closedBall x₀ ρ,
            let g := fun x ↦ -h x
            let d := (R - ρ) / 2
            let s := (ρ + R) / 2
            0 < g z → d ^ 2 * δ_h < ballSup g x₀ s →
              g z ^ (N + 1) ≤
                C₁ * (ballSup g x₀ R) ^ N * (r / (R - ρ)) ^ N *
                  (⨍ x in Metric.ball x₀ (2 * r), g x) := by
  have hN : 1 ≤ N := hk1.trans hkN
  have hCj_ex : ∀ j : Fin k, ∃ Cj : ℝ, 0 < Cj ∧
      (j.1 = 0 → Cj = 2) ∧
      (1 ≤ j.1 →
        ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {r₁ r₂ M : ℝ}, 0 < r₁ → r₁ < r₂ →
          ∀ {u : EuclideanSpace ℝ (Fin N) → ℝ}, ContDiff ℝ 3 u →
            (∀ x ∈ Metric.ball x₀ r₂, IsKAdmissibleMatrix k (euclidHessian u x)) →
            (∀ x ∈ Metric.ball x₀ r₂, u x ≤ 0) →
            (∀ x ∈ Metric.ball x₀ r₂, -M ≤ u x) →
            (∫ x in Metric.ball x₀ r₁, kHessianOp j.1 u x) ≤
              Cj * ((r₂ - r₁) ^ (2 * j.1))⁻¹ * M ^ (j.1 - 1) *
                ∫ x in Metric.ball x₀ r₂, (-u x)) := fun j ↦ by
    by_cases hj0 : j.1 = 0
    · exact ⟨2, by norm_num, fun _ ↦ rfl, fun h ↦ by omega⟩
    · obtain ⟨C, hC_pos, hC⟩ :=
        integral_kHessianOp_ball_le_mul_avg N j.1 (by omega) (by omega)
      exact ⟨C, hC_pos, fun h ↦ absurd h hj0, fun _ x₀ r₁ r₂ M hr₁ h12 u hu ha hnp hlo ↦
        hC (by omega) hkN x₀ hr₁ h12 hu ha hnp hlo⟩
  choose Cj hCj_pos hCj0 hCj_bd using hCj_ex
  set S_const : ℝ := ∑ j : Fin k,
    (Nat.choose (N - j.1) (k - 1 - j.1) : ℝ) * (2 : ℝ) ^ (k - 1 - j.1) * Cj j
  have hS_pos : 0 < S_const := by
    have h0mem : (⟨0, hk1⟩ : Fin k) ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ _
    have h0pos : 0 < (Nat.choose (N - 0) (k - 1 - 0) : ℝ) * (2 : ℝ) ^ (k - 1 - 0) *
        Cj ⟨0, hk1⟩ := by
      have hc : 0 < (Nat.choose (N - 0) (k - 1 - 0) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      exact mul_pos (mul_pos hc (by positivity)) (hCj_pos _)
    have hnn : ∀ j : Fin k, 0 ≤ (Nat.choose (N - j.1) (k - 1 - j.1) : ℝ) *
        (2 : ℝ) ^ (k - 1 - j.1) * Cj j := fun j ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (hCj_pos j).le
    exact lt_of_lt_of_le h0pos (Finset.single_le_sum (fun j _ ↦ hnn j) h0mem)
  set C_det : ℝ := (((2 : ℝ) ^ N + 2) * 3) ^ (N - k + 1)
  set C₁ : ℝ := (16 : ℝ) ^ N * C_det * S_const
  refine ⟨C₁, by positivity, ?_⟩
  intro x₀ r ρ R δ_h hr hρ hρR hR hδh h hh_cd hh_adm hh_not hh_np z hz g d s hgz hMs_gt
  have hd_pos : 0 < d := by dsimp only [d]; linarith
  have hs_pos : 0 < s := by dsimp only [s]; linarith
  have hsr : s < R := by dsimp only [s]; linarith
  have hR_pos : 0 < R := by linarith
  have hρs : ρ ≤ s := by dsimp only [s]; linarith
  have hg_cont : Continuous g := hh_cd.continuous.neg
  have hg_nn : ∀ x ∈ Metric.closedBall x₀ (2 * r), 0 ≤ g x := fun x hx ↦
    neg_nonneg.mpr (hh_np x hx)
  set M_s : ℝ := ballSup g x₀ s
  set M_R : ℝ := ballSup g x₀ R
  have hMs_pos : 0 < M_s := lt_of_le_of_lt (mul_nonneg (sq_nonneg d) hδh) hMs_gt
  have hMs_le_MR : M_s ≤ M_R := ballSup_mono hg_cont hs_pos.le hsr.le
  have hMR_pos : 0 < M_R := lt_of_lt_of_le hMs_pos hMs_le_MR
  have hgz_le_Ms : g z ≤ M_s := le_ballSup hg_cont (Metric.closedBall_subset_closedBall hρs hz)
  have hgz_le_MR : g z ≤ M_R := hgz_le_Ms.trans hMs_le_MR
  have hh2 : ContDiff ℝ 2 h := hh_cd.of_le (by norm_num)
  let F : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ g x - (M_s / d ^ 2) * ‖x - z‖ ^ 2
  have hF_cd2 : ContDiff ℝ 2 F :=
    hh2.neg.sub (contDiff_const.mul (contDiff_norm_sq_sub_h 2 z))
  have hbd_sub_s : Metric.closedBall z d ⊆ Metric.closedBall x₀ s := fun y hy ↦ by
    rw [Metric.mem_closedBall]
    have h1 : dist y z ≤ d := Metric.mem_closedBall.mp hy
    have h2 : dist z x₀ ≤ ρ := Metric.mem_closedBall.mp hz
    dsimp only [s, d] at *; linarith [dist_triangle y z x₀]
  have hball_sub_s : Metric.ball z d ⊆ Metric.ball x₀ s := fun y hy ↦ by
    rw [Metric.mem_ball]
    have h1 : dist y z < d := Metric.mem_ball.mp hy
    have h2 : dist z x₀ ≤ ρ := Metric.mem_closedBall.mp hz
    dsimp only [s, d] at *; linarith [dist_triangle y z x₀]
  have hF_fr : ∀ y ∈ frontier (Metric.ball z d), F y ≤ 0 := fun y hy ↦ by
    have hcl : y ∈ Metric.closedBall z d := closure_ball_subset_closedBall hy.1
    have hout : ¬ dist y z < d := fun hlt ↦ hy.2 (by rw [Metric.isOpen_ball.interior_eq]; exact hlt)
    have hdist : dist y z = d := le_antisymm (Metric.mem_closedBall.mp hcl) (not_lt.mp hout)
    have hnorm : ‖y - z‖ = d := by rwa [← dist_eq_norm]
    have hgy : g y ≤ M_s := le_ballSup hg_cont (hbd_sub_s hcl)
    dsimp only [F]
    rw [hnorm, div_mul_cancel₀ _ (sq_pos_of_pos hd_pos).ne']
    linarith only [hgy]
  let Γ' : Set (EuclideanSpace ℝ (Fin N)) :=
    upperContactSet F (Metric.ball z d) ∩ {y | g z / 2 ≤ g y}
  have hΓ'_meas : MeasurableSet Γ' :=
    (measurableSet_upperContactSet Metric.isOpen_ball
      (hF_cd2.of_le (by norm_num)).contDiffOn).inter
      (isClosed_le continuous_const hg_cont).measurableSet
  have hΓ'_sub_s : Γ' ⊆ Metric.ball x₀ s := fun y hy ↦
    hball_sub_s (upperContactSet_subset hy.1)
  have hΓ'_sub_2r : Γ' ⊆ Metric.ball x₀ (2 * r) :=
    hΓ'_sub_s.trans (Metric.ball_subset_ball (by linarith))
  have hball_sub_img : Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (g z / (4 * d)) ⊆
      ∇ F '' Γ' := by
    intro p hp
    rw [mem_ball_zero_iff] at hp
    have hdiam_pos : 0 < Metric.diam (Metric.ball z d) := diam_ball_pos hN z hd_pos
    have hdiam_le : Metric.diam (Metric.ball z d) ≤ 2 * d := Metric.diam_ball hd_pos.le
    have hp_in : p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N))
        ((F z - 0) / Metric.diam (Metric.ball z d)) := by
      rw [mem_ball_zero_iff]
      have hFz : F z = g z := by simp [F]
      rw [hFz, sub_zero]
      have hdiv_le : g z / (4 * d) ≤ g z / Metric.diam (Metric.ball z d) :=
        div_le_div_of_nonneg_left hgz.le hdiam_pos (by linarith only [hdiam_le, hd_pos])
      exact hp.trans_le hdiv_le
    have himg := ball_subset_image_gradient_upperContactSet Metric.isBounded_ball
      Metric.isOpen_ball hF_cd2.continuous.continuousOn
      (hF_cd2.differentiable (by norm_num)).differentiableOn hF_fr
      (Metric.mem_ball_self hd_pos) hp_in
    obtain ⟨y, hy_cs, hgrad_y⟩ := himg
    refine ⟨y, ⟨hy_cs, ?_⟩, hgrad_y⟩
    have hmem := ((mem_upperContactSet_iff_gradient Metric.isOpen_ball
      (hF_cd2.differentiable (by norm_num)).differentiableOn).mp hy_cs).2 z
      (Metric.mem_ball_self hd_pos)
    rw [hgrad_y] at hmem
    have hFz : F z = g z := by simp [F]
    have hFy_le : F y ≤ g y := by
      dsimp only [F]
      have hq : 0 ≤ (M_s / d ^ 2) * ‖y - z‖ ^ 2 := by positivity
      linarith only [hq]
    have hyz : ‖z - y‖ < d := by
      rw [← dist_eq_norm, dist_comm]; exact Metric.mem_ball.mp (upperContactSet_subset hy_cs)
    have hcs : ⟪p, z - y⟫ ≤ g z / 4 := by
      calc ⟪p, z - y⟫ ≤ |⟪p, z - y⟫| := le_abs_self _
        _ ≤ ‖p‖ * ‖z - y‖ := abs_real_inner_le_norm p (z - y)
        _ ≤ (g z / (4 * d)) * d := mul_le_mul hp.le hyz.le (norm_nonneg _) (by positivity)
        _ = g z / 4 := by field_simp [hd_pos.ne']
    change g z / 2 ≤ g y
    linarith only [hmem, hFz, hFy_le, hcs, hgz]
  -- Measure estimate on `ball 0 (g z / (4 * d))` via change of variables.
  have hmeas_le : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (g z / (4 * d))) ≤
      ∫⁻ y in Γ', ENNReal.ofReal |(hessianOperator F y).det| :=
    (measure_mono hball_sub_img).trans
      (addHaar_image_le_lintegral_abs_det_fderiv volume hΓ'_meas fun _ _ ↦
        (hF_cd2.contDiffAt.hasFDerivAt_gradient).hasFDerivWithinAt)
  let R_fn : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦
    (((2 : ℝ) ^ N + 2) * (3 * M_R / d ^ 2)) ^ (N - k + 1) *
      ∑ j ∈ Finset.range k,
        (Nat.choose (N - j) (k - 1 - j) : ℝ) * (2 * M_R / d ^ 2) ^ (k - 1 - j) *
          kHessianOp j h y
  have hR_int_j : ∀ j ∈ Finset.range k, IntegrableOn (fun y ↦
      (Nat.choose (N - j) (k - 1 - j) : ℝ) * (2 * M_R / d ^ 2) ^ (k - 1 - j) *
        kHessianOp j h y) Γ' := fun j _ ↦
    (((continuous_const.mul (continuous_kHessianOp_h hh2)).continuousOn.integrableOn_compact
      (isCompact_closedBall x₀ (2 * r))).mono_set
      (hΓ'_sub_2r.trans Metric.ball_subset_closedBall))
  have hR_int : IntegrableOn R_fn Γ' :=
    (integrable_finset_sum_h (Finset.range k) _ hR_int_j).const_mul _
  have hR_nn : ∀ y ∈ Γ', 0 ≤ R_fn y := fun y hy ↦ by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j hj ↦ ?_)
    have hjk : j < k := Finset.mem_range.mp hj
    have hSj_nn : 0 ≤ kHessianOp j h y := by
      by_cases hj0 : j = 0
      · subst hj0; simp
      · rw [kHessianOp_def]
        exact ((isKAdmissibleMatrix_iff k _).mp (hh_adm y (hΓ'_sub_2r hy))).2 j (by omega) hjk.le
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) hSj_nn
  have hpt_det : ∀ y ∈ Γ', |(hessianOperator F y).det| ≤ R_fn y := fun y hy ↦
    abp_contact_pointwise_bound hk1 hkN hd_pos hδh rfl hz hR hMs_gt hMs_le_MR hh_cd hh_adm hh_not
      y hy.1
  have hlint_le : (∫⁻ y in Γ', ENNReal.ofReal |(hessianOperator F y).det|) ≤
      ENNReal.ofReal (∫ y in Γ', R_fn y) := by
    calc (∫⁻ y in Γ', ENNReal.ofReal |(hessianOperator F y).det|)
        ≤ ∫⁻ y in Γ', ENNReal.ofReal (R_fn y) :=
          lintegral_mono_ae ((ae_restrict_iff' hΓ'_meas).mpr
            (Eventually.of_forall fun y hy ↦ ENNReal.ofReal_le_ofReal (hpt_det y hy)))
      _ = ENNReal.ofReal (∫ y in Γ', R_fn y) :=
          (ofReal_integral_eq_lintegral_ofReal hR_int
            ((ae_restrict_iff' hΓ'_meas).mpr (Eventually.of_forall hR_nn))).symm
  have hvol_real_le : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (g z / (4 * d))) ≤
      ∫ y in Γ', R_fn y := by
    have h1 := hmeas_le.trans hlint_le
    have h2 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (g z / (4 * d))) =
        ENNReal.ofReal (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (g z / (4 * d)))) :=
      (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
    rw [h2] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg hΓ'_meas hR_nn)).mp h1
  -- Expand `∫_{Γ'} R_fn` and bound each term by `∫_{ball x₀ (2 * r)} g`.
  have hR_eval : ∫ y in Γ', R_fn y =
      (((2 : ℝ) ^ N + 2) * (3 * M_R / d ^ 2)) ^ (N - k + 1) *
        ∑ j ∈ Finset.range k,
          (Nat.choose (N - j) (k - 1 - j) : ℝ) * (2 * M_R / d ^ 2) ^ (k - 1 - j) *
            ∫ y in Γ', kHessianOp j h y := by
    dsimp only [R_fn]
    rw [integral_const_mul, integral_finset_sum_h (Finset.range k) _ hR_int_j]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  have hint_g2r : IntegrableOn g (Metric.ball x₀ (2 * r)) :=
    (hg_cont.continuousOn.integrableOn_compact
      (isCompact_closedBall x₀ (2 * r))).mono_set Metric.ball_subset_closedBall
  have hmarkov : g z * volume.real Γ' ≤ 2 * ∫ x in Metric.ball x₀ (2 * r), g x := by
    have h1 : (g z / 2) * volume.real Γ' ≤ ∫ y in Γ', g y := by
      have hfin : volume Γ' ≠ ⊤ :=
        ((measure_mono hΓ'_sub_2r).trans_lt measure_ball_lt_top).ne
      have hle := setIntegral_mono_on (integrableOn_const hfin) (hint_g2r.mono_set hΓ'_sub_2r)
        hΓ'_meas (fun y hy ↦ hy.2)
      rw [setIntegral_const, smul_eq_mul, mul_comm] at hle
      exact hle
    have h2 : (∫ y in Γ', g y) ≤ ∫ x in Metric.ball x₀ (2 * r), g x :=
      setIntegral_mono_set hint_g2r
        ((ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall fun x hx ↦
          hg_nn x (Metric.ball_subset_closedBall hx)))
        (Eventually.of_forall hΓ'_sub_2r)
    linarith only [h1, h2]
  have hterm_bd : ∀ j : Fin k,
      g z * ((((2 : ℝ) ^ N + 2) * (3 * M_R / d ^ 2)) ^ (N - k + 1) *
        ((Nat.choose (N - j.1) (k - 1 - j.1) : ℝ) * (2 * M_R / d ^ 2) ^ (k - 1 - j.1) *
          ∫ y in Γ', kHessianOp j.1 h y)) ≤
      C_det * ((Nat.choose (N - j.1) (k - 1 - j.1) : ℝ) * (2 : ℝ) ^ (k - 1 - j.1) * Cj j) *
        (M_R ^ N / d ^ (2 * N)) * ∫ x in Metric.ball x₀ (2 * r), g x := by
    intro j
    by_cases hj0 : j.1 = 0
    · have hint0 : ∫ y in Γ', kHessianOp j.1 h y = volume.real Γ' := by
        rw [hj0]; simp [smul_eq_mul]
      rw [hint0, hCj0 j hj0, hj0]
      have hpowA : (((2 : ℝ) ^ N + 2) * (3 * M_R / d ^ 2)) ^ (N - k + 1) =
          C_det * (M_R ^ (N - k + 1) / (d ^ 2) ^ (N - k + 1)) := by
        dsimp only [C_det]
        rw [show ((2 : ℝ) ^ N + 2) * (3 * M_R / d ^ 2) =
            (((2 : ℝ) ^ N + 2) * 3) * (M_R / d ^ 2) by ring, mul_pow, div_pow]
      have hpowB : (2 * M_R / d ^ 2) ^ (k - 1 - 0) =
          (2 : ℝ) ^ (k - 1 - 0) * (M_R ^ (k - 1) / (d ^ 2) ^ (k - 1)) := by
        rw [Nat.sub_zero, show 2 * M_R / d ^ 2 = 2 * (M_R / d ^ 2) by ring, mul_pow, div_pow]
      have hexp : (N - k + 1) + (k - 1) = N := by omega
      have hpow_comb : (M_R ^ (N - k + 1) / (d ^ 2) ^ (N - k + 1)) *
          (M_R ^ (k - 1) / (d ^ 2) ^ (k - 1)) = M_R ^ N / d ^ (2 * N) := by
        rw [div_mul_div_comm, ← pow_add, ← pow_add, hexp, ← pow_mul]
      have hnn_f : 0 ≤ C_det * ((Nat.choose (N - 0) (k - 1 - 0) : ℝ) * (2 : ℝ) ^ (k - 1 - 0)) *
          (M_R ^ N / d ^ (2 * N)) := by positivity
      calc g z * ((((2 : ℝ) ^ N + 2) * (3 * M_R / d ^ 2)) ^ (N - k + 1) *
              ((Nat.choose (N - 0) (k - 1 - 0) : ℝ) * (2 * M_R / d ^ 2) ^ (k - 1 - 0) *
                volume.real Γ'))
          = (C_det * ((Nat.choose (N - 0) (k - 1 - 0) : ℝ) * (2 : ℝ) ^ (k - 1 - 0)) *
              ((M_R ^ (N - k + 1) / (d ^ 2) ^ (N - k + 1)) *
                (M_R ^ (k - 1) / (d ^ 2) ^ (k - 1)))) * (g z * volume.real Γ') := by
              rw [hpowA, hpowB]; ring
        _ = (C_det * ((Nat.choose (N - 0) (k - 1 - 0) : ℝ) * (2 : ℝ) ^ (k - 1 - 0)) *
              (M_R ^ N / d ^ (2 * N))) * (g z * volume.real Γ') := by rw [hpow_comb]
        _ ≤ (C_det * ((Nat.choose (N - 0) (k - 1 - 0) : ℝ) * (2 : ℝ) ^ (k - 1 - 0)) *
              (M_R ^ N / d ^ (2 * N))) * (2 * ∫ x in Metric.ball x₀ (2 * r), g x) :=
              mul_le_mul_of_nonneg_left hmarkov hnn_f
        _ = C_det * ((Nat.choose (N - 0) (k - 1 - 0) : ℝ) * (2 : ℝ) ^ (k - 1 - 0) * 2) *
              (M_R ^ N / d ^ (2 * N)) * ∫ x in Metric.ball x₀ (2 * r), g x := by ring
    · have hj1 : 1 ≤ j.1 := by omega
      have hSj_int_s : IntegrableOn (fun y ↦ kHessianOp j.1 h y) (Metric.ball x₀ s) :=
        ((continuous_kHessianOp_h hh2).continuousOn.integrableOn_compact
          (isCompact_closedBall x₀ s)).mono_set Metric.ball_subset_closedBall
      have hSj_mono : (∫ y in Γ', kHessianOp j.1 h y) ≤
          ∫ y in Metric.ball x₀ s, kHessianOp j.1 h y :=
        setIntegral_mono_set hSj_int_s
          ((ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall fun y hy ↦ by
            rw [kHessianOp_def]
            exact ((isKAdmissibleMatrix_iff k _).mp
              (hh_adm y (Metric.ball_subset_ball (by linarith) hy))).2 j.1 hj1 (by omega)))
          (Eventually.of_forall hΓ'_sub_s)
      have hibp := hCj_bd j hj1 x₀ hs_pos hsr hh_cd
        (fun x hx ↦ hh_adm x (Metric.ball_subset_ball hR.le hx))
        (fun x hx ↦ hh_np x (Metric.ball_subset_closedBall (Metric.ball_subset_ball hR.le hx)))
        (fun x hx ↦ by
          have h1 : g x ≤ M_R := le_ballSup hg_cont (Metric.ball_subset_closedBall hx)
          dsimp only [g] at h1; linarith only [h1])
      have hint_g_mono : (∫ x in Metric.ball x₀ R, (-h x)) ≤
          ∫ x in Metric.ball x₀ (2 * r), g x :=
        setIntegral_mono_set hint_g2r
          ((ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall fun x hx ↦
            hg_nn x (Metric.ball_subset_closedBall hx)))
          (Eventually.of_forall (Metric.ball_subset_ball hR.le))
      have hRs_eq : R - s = d := by dsimp only [s, d]; ring
      rw [hRs_eq] at hibp
      have hcoeff_ibp_nn : 0 ≤ Cj j * (d ^ (2 * j.1))⁻¹ * M_R ^ (j.1 - 1) :=
        mul_nonneg (mul_nonneg (hCj_pos j).le (by positivity)) (by positivity)
      have hI_le : (∫ y in Γ', kHessianOp j.1 h y) ≤
          Cj j * (d ^ (2 * j.1))⁻¹ * M_R ^ (j.1 - 1) * ∫ x in Metric.ball x₀ (2 * r), g x :=
        hSj_mono.trans (hibp.trans (mul_le_mul_of_nonneg_left hint_g_mono hcoeff_ibp_nn))
      have hpowA : (((2 : ℝ) ^ N + 2) * (3 * M_R / d ^ 2)) ^ (N - k + 1) =
          C_det * (M_R ^ (N - k + 1) / d ^ (2 * (N - k + 1))) := by
        dsimp only [C_det]
        rw [show ((2 : ℝ) ^ N + 2) * (3 * M_R / d ^ 2) =
            (((2 : ℝ) ^ N + 2) * 3) * (M_R / d ^ 2) by ring, mul_pow, div_pow, ← pow_mul]
      have hpowB : (2 * M_R / d ^ 2) ^ (k - 1 - j.1) =
          (2 : ℝ) ^ (k - 1 - j.1) * (M_R ^ (k - 1 - j.1) / d ^ (2 * (k - 1 - j.1))) := by
        rw [show 2 * M_R / d ^ 2 = 2 * (M_R / d ^ 2) by ring, mul_pow, div_pow, ← pow_mul]
      have hexpM : (N - k + 1) + (k - 1 - j.1) + (j.1 - 1) = N - 1 := by omega
      have hexpD : 2 * (N - k + 1) + 2 * (k - 1 - j.1) + 2 * j.1 = 2 * N := by omega
      have hpow_comb : (M_R ^ (N - k + 1) / d ^ (2 * (N - k + 1))) *
            (M_R ^ (k - 1 - j.1) / d ^ (2 * (k - 1 - j.1))) *
            ((d ^ (2 * j.1))⁻¹ * M_R ^ (j.1 - 1)) = M_R ^ (N - 1) / d ^ (2 * N) := by
        rw [show (d ^ (2 * j.1))⁻¹ * M_R ^ (j.1 - 1) = M_R ^ (j.1 - 1) / d ^ (2 * j.1) by ring,
          div_mul_div_comm, div_mul_div_comm, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
          hexpM, hexpD]
      have hgz_M : g z * M_R ^ (N - 1) ≤ M_R ^ N := by
        calc g z * M_R ^ (N - 1) ≤ M_R * M_R ^ (N - 1) :=
              mul_le_mul_of_nonneg_right hgz_le_MR (by positivity)
          _ = M_R ^ (N - 1 + 1) := (pow_succ' M_R (N - 1)).symm
          _ = M_R ^ N := by congr 1; omega
      have hI_nn : 0 ≤ ∫ x in Metric.ball x₀ (2 * r), g x :=
        setIntegral_nonneg measurableSet_ball fun x hx ↦
          hg_nn x (Metric.ball_subset_closedBall hx)
      have hpre_nn : 0 ≤ g z * ((((2 : ℝ) ^ N + 2) * (3 * M_R / d ^ 2)) ^ (N - k + 1) *
          ((Nat.choose (N - j.1) (k - 1 - j.1) : ℝ) * (2 * M_R / d ^ 2) ^ (k - 1 - j.1))) := by
        positivity
      calc g z * ((((2 : ℝ) ^ N + 2) * (3 * M_R / d ^ 2)) ^ (N - k + 1) *
              ((Nat.choose (N - j.1) (k - 1 - j.1) : ℝ) * (2 * M_R / d ^ 2) ^ (k - 1 - j.1) *
                ∫ y in Γ', kHessianOp j.1 h y))
          = (g z * ((((2 : ℝ) ^ N + 2) * (3 * M_R / d ^ 2)) ^ (N - k + 1) *
              ((Nat.choose (N - j.1) (k - 1 - j.1) : ℝ) *
                (2 * M_R / d ^ 2) ^ (k - 1 - j.1)))) *
              ∫ y in Γ', kHessianOp j.1 h y := by ring
        _ ≤ (g z * ((((2 : ℝ) ^ N + 2) * (3 * M_R / d ^ 2)) ^ (N - k + 1) *
              ((Nat.choose (N - j.1) (k - 1 - j.1) : ℝ) *
                (2 * M_R / d ^ 2) ^ (k - 1 - j.1)))) *
              (Cj j * (d ^ (2 * j.1))⁻¹ * M_R ^ (j.1 - 1) *
                ∫ x in Metric.ball x₀ (2 * r), g x) :=
              mul_le_mul_of_nonneg_left hI_le hpre_nn
        _ = C_det * ((Nat.choose (N - j.1) (k - 1 - j.1) : ℝ) * (2 : ℝ) ^ (k - 1 - j.1) * Cj j) *
              (g z * ((M_R ^ (N - k + 1) / d ^ (2 * (N - k + 1))) *
                (M_R ^ (k - 1 - j.1) / d ^ (2 * (k - 1 - j.1))) *
                ((d ^ (2 * j.1))⁻¹ * M_R ^ (j.1 - 1)))) *
              ∫ x in Metric.ball x₀ (2 * r), g x := by rw [hpowA, hpowB]; ring
        _ = C_det * ((Nat.choose (N - j.1) (k - 1 - j.1) : ℝ) * (2 : ℝ) ^ (k - 1 - j.1) * Cj j) *
              (g z * M_R ^ (N - 1) / d ^ (2 * N)) * ∫ x in Metric.ball x₀ (2 * r), g x := by
              rw [hpow_comb, mul_div_assoc]
        _ ≤ C_det * ((Nat.choose (N - j.1) (k - 1 - j.1) : ℝ) * (2 : ℝ) ^ (k - 1 - j.1) * Cj j) *
              (M_R ^ N / d ^ (2 * N)) * ∫ x in Metric.ball x₀ (2 * r), g x :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right hgz_M (by positivity))
                  (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
                    (by positivity)) (hCj_pos j).le)))
                hI_nn
  -- Sum over `j ∈ Finset.range k` (bijected with `Fin k`).
  have hsum_bd : g z * (∫ y in Γ', R_fn y) ≤
      C_det * S_const * (M_R ^ N / d ^ (2 * N)) * ∫ x in Metric.ball x₀ (2 * r), g x := by
    rw [hR_eval, ← mul_assoc, Finset.mul_sum]
    have hbij : ∑ j ∈ Finset.range k,
          g z * (((2 : ℝ) ^ N + 2) * (3 * M_R / d ^ 2)) ^ (N - k + 1) *
            ((Nat.choose (N - j) (k - 1 - j) : ℝ) * (2 * M_R / d ^ 2) ^ (k - 1 - j) *
              ∫ y in Γ', kHessianOp j h y) =
        ∑ j : Fin k,
          g z * ((((2 : ℝ) ^ N + 2) * (3 * M_R / d ^ 2)) ^ (N - k + 1) *
            ((Nat.choose (N - j.1) (k - 1 - j.1) : ℝ) * (2 * M_R / d ^ 2) ^ (k - 1 - j.1) *
              ∫ y in Γ', kHessianOp j.1 h y)) := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    calc ∑ j ∈ Finset.range k,
            g z * (((2 : ℝ) ^ N + 2) * (3 * M_R / d ^ 2)) ^ (N - k + 1) *
              ((Nat.choose (N - j) (k - 1 - j) : ℝ) * (2 * M_R / d ^ 2) ^ (k - 1 - j) *
                ∫ y in Γ', kHessianOp j h y)
        = ∑ j : Fin k,
            g z * ((((2 : ℝ) ^ N + 2) * (3 * M_R / d ^ 2)) ^ (N - k + 1) *
              ((Nat.choose (N - j.1) (k - 1 - j.1) : ℝ) * (2 * M_R / d ^ 2) ^ (k - 1 - j.1) *
                ∫ y in Γ', kHessianOp j.1 h y)) := hbij
      _ ≤ ∑ j : Fin k,
            C_det * ((Nat.choose (N - j.1) (k - 1 - j.1) : ℝ) * (2 : ℝ) ^ (k - 1 - j.1) * Cj j) *
              (M_R ^ N / d ^ (2 * N)) * ∫ x in Metric.ball x₀ (2 * r), g x :=
            Finset.sum_le_sum fun j _ ↦ hterm_bd j
      _ = C_det * S_const * (M_R ^ N / d ^ (2 * N)) * ∫ x in Metric.ball x₀ (2 * r), g x := by
            dsimp only [S_const]
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
  -- Cancel `ω` and rearrange powers of `d` and `g z`.
  set ω : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)
  have hω_pos : 0 < ω := volume_real_ball_pos 0 one_pos
  have hstep_comb : g z * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N))
      (g z / (4 * d))) ≤
      C_det * S_const * (M_R ^ N / d ^ (2 * N)) * ∫ x in Metric.ball x₀ (2 * r), g x :=
    (mul_le_mul_of_nonneg_left hvol_real_le hgz.le).trans hsum_bd
  rw [volume_real_ball 0 (div_pos hgz (by positivity : 0 < 4 * d))] at hstep_comb
  have hvol2r : volume.real (Metric.ball x₀ (2 * r)) = (2 * r) ^ N * ω :=
    volume_real_ball x₀ (by positivity)
  have hint_eq : ∫ x in Metric.ball x₀ (2 * r), g x =
      (2 * r) ^ N * ω * (⨍ x in Metric.ball x₀ (2 * r), g x) := by
    have hv_pos : 0 < volume.real (Metric.ball x₀ (2 * r)) :=
      volume_real_ball_pos x₀ (by positivity)
    rw [setAverage_eq, smul_eq_mul, ← hvol2r, ← mul_assoc, mul_inv_cancel₀ hv_pos.ne', one_mul]
  rw [hint_eq] at hstep_comb
  have hlhs_simp : g z * ((g z / (4 * d)) ^ N * ω) =
      ω * (g z ^ (N + 1) / ((4 : ℝ) ^ N * d ^ N)) := by
    rw [div_pow, mul_pow, pow_succ']; ring
  have hrhs_simp : C_det * S_const * (M_R ^ N / d ^ (2 * N)) *
      ((2 * r) ^ N * ω * (⨍ x in Metric.ball x₀ (2 * r), g x)) =
      ω * (C_det * S_const * M_R ^ N * ((2 * r) ^ N / d ^ (2 * N)) *
        (⨍ x in Metric.ball x₀ (2 * r), g x)) := by ring
  rw [hlhs_simp, hrhs_simp] at hstep_comb
  have hcancel := le_of_mul_le_mul_left hstep_comb hω_pos
  have hmul_d : g z ^ (N + 1) ≤
      (4 : ℝ) ^ N * d ^ N *
        (C_det * S_const * M_R ^ N * ((2 * r) ^ N / d ^ (2 * N)) *
          (⨍ x in Metric.ball x₀ (2 * r), g x)) := by
    have hpos : 0 < (4 : ℝ) ^ N * d ^ N := by positivity
    have h1 := mul_le_mul_of_nonneg_left hcancel hpos.le
    rwa [mul_div_cancel₀ _ hpos.ne'] at h1
  have hr_d_eq : (4 : ℝ) ^ N * d ^ N * ((2 * r) ^ N / d ^ (2 * N)) =
      (16 : ℝ) ^ N * (r / (R - ρ)) ^ N := by
    have hRρ : R - ρ = 2 * d := by dsimp only [d]; ring
    have hd2 : d ^ (2 * N) = d ^ N * d ^ N := by rw [two_mul, pow_add]
    have hdN : d ^ N ≠ 0 := (pow_pos hd_pos N).ne'
    have h16 : (16 : ℝ) ^ N = (4 : ℝ) ^ N * (2 : ℝ) ^ N * (2 : ℝ) ^ N := by
      rw [← mul_pow, ← mul_pow]; norm_num
    rw [hRρ, hd2, h16, mul_pow (2 : ℝ) r, div_pow r (2 * d), mul_pow (2 : ℝ) d]
    field_simp [hdN]
  have hfinal_eq : (4 : ℝ) ^ N * d ^ N *
        (C_det * S_const * M_R ^ N * ((2 * r) ^ N / d ^ (2 * N)) *
          (⨍ x in Metric.ball x₀ (2 * r), g x)) =
      C₁ * M_R ^ N * (r / (R - ρ)) ^ N * (⨍ x in Metric.ball x₀ (2 * r), g x) := by
    calc (4 : ℝ) ^ N * d ^ N *
          (C_det * S_const * M_R ^ N * ((2 * r) ^ N / d ^ (2 * N)) *
            (⨍ x in Metric.ball x₀ (2 * r), g x))
        = ((4 : ℝ) ^ N * d ^ N * ((2 * r) ^ N / d ^ (2 * N))) *
            (C_det * S_const * M_R ^ N * (⨍ x in Metric.ball x₀ (2 * r), g x)) := by ring
      _ = ((16 : ℝ) ^ N * (r / (R - ρ)) ^ N) *
            (C_det * S_const * M_R ^ N * (⨍ x in Metric.ball x₀ (2 * r), g x)) := by rw [hr_d_eq]
      _ = C₁ * M_R ^ N * (r / (R - ρ)) ^ N * (⨍ x in Metric.ball x₀ (2 * r), g x) := by
            dsimp only [C₁]; ring
  linarith only [hmul_d, hfinal_eq]

private lemma ballSup_step_le {C₁ : ℝ} (hC₁ : 0 < C₁) {r ρ R δ_h I : ℝ}
    (hr : 0 < r) (hρ : r ≤ ρ) (hρR : ρ < R) (hR : R < 2 * r) (hδh : 0 ≤ δ_h) (hI : 0 ≤ I)
    {Mρ Ms MR : ℝ} (hMρ_nn : 0 ≤ Mρ) (hMρ_le_Ms : Mρ ≤ Ms) (hMs_le_MR : Ms ≤ MR)
    (hstep : 0 < Mρ → ((R - ρ) / 2) ^ 2 * δ_h < Ms →
      Mρ ^ (N + 1) ≤ C₁ * MR ^ N * (r / (R - ρ)) ^ N * I) :
    let θ : ℝ := (1 / 2 : ℝ) ^ (N + 1)
    Mρ ≤ θ * MR + (C₁ * ((2 : ℝ) ^ (N + 1)) ^ N) * (r / (R - ρ)) ^ N * I + r ^ 2 * δ_h := by
  intro θ
  have hθ_pos : 0 < θ := by positivity
  have hMR_nn : 0 ≤ MR := hMρ_nn.trans (hMρ_le_Ms.trans hMs_le_MR)
  have ht2_nn : 0 ≤ (C₁ * ((2 : ℝ) ^ (N + 1)) ^ N) * (r / (R - ρ)) ^ N * I :=
    mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (div_nonneg hr.le (sub_pos.mpr hρR).le) _))
      hI
  have ht3_nn : 0 ≤ r ^ 2 * δ_h := mul_nonneg (sq_nonneg r) hδh
  by_cases hMρ0 : Mρ ≤ 0
  · linarith only [hMρ0, mul_nonneg hθ_pos.le hMR_nn, ht2_nn, ht3_nn]
  push Not at hMρ0
  by_cases hsmall : Ms ≤ ((R - ρ) / 2) ^ 2 * δ_h
  · have hd_lt : (R - ρ) / 2 ≤ r := by linarith only [hρ, hR, hr]
    have hsq : ((R - ρ) / 2) ^ 2 ≤ r ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hρR]) hd_lt 2
    have hle : Mρ ≤ r ^ 2 * δ_h :=
      (hMρ_le_Ms.trans hsmall).trans (mul_le_mul_of_nonneg_right hsq hδh)
    linarith only [hle, mul_nonneg hθ_pos.le hMR_nn, ht2_nn]
  push Not at hsmall
  by_cases hratio : Mρ ≤ θ * MR
  · linarith only [hratio, ht2_nn, ht3_nn]
  push Not at hratio
  have hMR_lt : MR < (2 : ℝ) ^ (N + 1) * Mρ := by
    have h1 := mul_lt_mul_of_pos_left hratio (by positivity : 0 < (2 : ℝ) ^ (N + 1))
    have hinv : (2 : ℝ) ^ (N + 1) * θ = 1 := by
      dsimp only [θ]; rw [← mul_pow]; norm_num
    rw [← mul_assoc, hinv, one_mul] at h1
    exact h1
  have hpow_bd := hstep hMρ0 hsmall
  have hMR_pow : MR ^ N ≤ ((2 : ℝ) ^ (N + 1) * Mρ) ^ N :=
    pow_le_pow_left₀ hMR_nn hMR_lt.le N
  have hbound : Mρ ^ (N + 1) ≤
      (C₁ * ((2 : ℝ) ^ (N + 1)) ^ N * (r / (R - ρ)) ^ N * I) * Mρ ^ N := by
    calc Mρ ^ (N + 1)
        ≤ C₁ * MR ^ N * (r / (R - ρ)) ^ N * I := hpow_bd
      _ ≤ C₁ * ((2 : ℝ) ^ (N + 1) * Mρ) ^ N * (r / (R - ρ)) ^ N * I :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMR_pow hC₁.le)
                (pow_nonneg (div_nonneg hr.le (sub_pos.mpr hρR).le) _)) hI
      _ = (C₁ * ((2 : ℝ) ^ (N + 1)) ^ N * (r / (R - ρ)) ^ N * I) * Mρ ^ N := by
            rw [mul_pow]; ring
  rw [pow_succ'] at hbound
  have hle : Mρ ≤ C₁ * ((2 : ℝ) ^ (N + 1)) ^ N * (r / (R - ρ)) ^ N * I :=
    le_of_mul_le_mul_right (by linarith only [hbound]) (pow_pos hMρ0 N)
  linarith only [hle, mul_nonneg hθ_pos.le hMR_nn, ht3_nn]

/-- **$L^\infty$–$L^1$ Local Maximum Principle**: for $1 \le k \le N$, there exists
$C_{\mathrm{LMP}}(N, k) > 0$ such that for all $x_0$, $r > 0$, $\delta_h \ge 0$, and
$h \in C^3(\mathbb{R}^N)$ with $D^2 h \in \overline{\Gamma}_k$,
$D^2 h - \delta_h I \notin \Gamma_k$ on $B(x_0, 2r)$, and $h \le 0$ on $\overline{B(x_0, 2r)}$,
$\sup_{\overline{B(x_0, r)}} (-h) \le C_{\mathrm{LMP}}(N, k) \fint_{B(x_0, 2r)} (-h) +
2 r^2 \delta_h$. -/
theorem sup_neg_le_avg_of_almostKHarmonic (N k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    ∃ C_LMP : ℝ, 0 < C_LMP ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {r δ_h : ℝ}, 0 < r → 0 ≤ δ_h →
        ∀ {h : EuclideanSpace ℝ (Fin N) → ℝ}, ContDiff ℝ 3 h →
          (∀ x ∈ Metric.ball x₀ (2 * r), IsKAdmissibleMatrix k (euclidHessian h x)) →
          (∀ x ∈ Metric.ball x₀ (2 * r),
            ¬ IsStrictKAdmKW k (euclidHessian h x - δ_h • 1)) →
          (∀ x ∈ Metric.closedBall x₀ (2 * r), h x ≤ 0) →
          ∀ x ∈ Metric.closedBall x₀ r,
            (-h x) ≤ C_LMP * (⨍ y in Metric.ball x₀ (2 * r), (-h y)) + 2 * r ^ 2 * δ_h := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := abp_contact_step N k hk1 hkN
  set C₂ : ℝ := C₁ * ((2 : ℝ) ^ (N + 1)) ^ N
  set C_LMP : ℝ := 2 * C₂ * (2 : ℝ) ^ N
  refine ⟨C_LMP, by positivity, fun x₀ r δ_h hr hδh h hh_cd hh_adm hh_not hh_np x hx ↦ ?_⟩
  let g : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ -h y
  have hg_cont : Continuous g := hh_cd.continuous.neg
  have hg_nn : ∀ y ∈ Metric.closedBall x₀ (2 * r), 0 ≤ g y := fun y hy ↦
    neg_nonneg.mpr (hh_np y hy)
  set I : ℝ := ⨍ y in Metric.ball x₀ (2 * r), g y
  have hI_nn : 0 ≤ I := by
    dsimp only [I]; rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
      (setIntegral_nonneg measurableSet_ball fun y hy ↦
        hg_nn y (Metric.ball_subset_closedBall hy))
  set θ : ℝ := (1 / 2 : ℝ) ^ (N + 1)
  have hθ_nn : 0 ≤ θ := by positivity
  have hθ_le_half : θ ≤ 1 / 2 := by
    dsimp only [θ]
    calc (1 / 2 : ℝ) ^ (N + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 2 := pow_one _
  have hθ_lt1 : θ < 1 := lt_of_le_of_lt hθ_le_half (by norm_num)
  have hθ2 : θ * (2 : ℝ) ^ N = 1 / 2 := by
    dsimp only [θ]; rw [pow_succ', mul_assoc, ← mul_pow]; norm_num
  let ρ : ℕ → ℝ := fun m ↦ r * (2 - (1 / 2 : ℝ) ^ m)
  have hρ_ge : ∀ m, r ≤ ρ m := fun m ↦ by
    dsimp only [ρ]
    have hpow : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h1 : 1 ≤ 2 - (1 / 2 : ℝ) ^ m := by linarith only [hpow]
    calc r = r * 1 := (mul_one r).symm
      _ ≤ r * (2 - (1 / 2 : ℝ) ^ m) := mul_le_mul_of_nonneg_left h1 hr.le
  have hρ_lt : ∀ m, ρ m < 2 * r := fun m ↦ by
    dsimp only [ρ]
    have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
    have h1 : 2 - (1 / 2 : ℝ) ^ m < 2 := by linarith only [hpow]
    have := mul_lt_mul_of_pos_left h1 hr
    linarith only [this]
  have hρ_diff : ∀ m, ρ (m + 1) - ρ m = r * (1 / 2 : ℝ) ^ (m + 1) := fun m ↦ by
    dsimp only [ρ]; rw [pow_succ]; ring
  have hstep_m : ∀ m : ℕ,
      ballSup g x₀ (ρ m) ≤ θ * ballSup g x₀ (ρ (m + 1)) +
        C₂ * (2 : ℝ) ^ N * (2 : ℝ) ^ (N * m) * I + r ^ 2 * δ_h := fun m ↦ by
    have hlt : ρ m < ρ (m + 1) := by
      have hpos : 0 < r * (1 / 2 : ℝ) ^ (m + 1) := by positivity
      linarith only [hρ_diff m, hpos]
    set sm : ℝ := (ρ m + ρ (m + 1)) / 2
    have hρm_nn : 0 ≤ ρ m := hr.le.trans (hρ_ge m)
    have hMρ_nn : 0 ≤ ballSup g x₀ (ρ m) :=
      (hg_nn x₀ (Metric.mem_closedBall_self (by positivity))).trans
        (le_ballSup hg_cont (Metric.mem_closedBall_self hρm_nn))
    have hratio_eq : r / (ρ (m + 1) - ρ m) = (2 : ℝ) ^ (m + 1) := by
      rw [hρ_diff m, one_div, inv_pow, div_mul_eq_div_div, div_self hr.ne', one_div, inv_inv]
    have hpow_eq : (r / (ρ (m + 1) - ρ m)) ^ N = (2 : ℝ) ^ N * (2 : ℝ) ^ (N * m) := by
      rw [hratio_eq, ← pow_mul, add_mul, one_mul, pow_add, mul_comm m N,
        mul_comm ((2 : ℝ) ^ (N * m))]
    have hraw := ballSup_step_le (N := N) (Mρ := ballSup g x₀ (ρ m)) (Ms := ballSup g x₀ sm)
      (MR := ballSup g x₀ (ρ (m + 1))) hC₁_pos hr (hρ_ge m) hlt (hρ_lt (m + 1)) hδh hI_nn
      hMρ_nn (ballSup_mono hg_cont hρm_nn (by dsimp only [sm]; linarith))
      (ballSup_mono hg_cont (by dsimp only [sm]; linarith) (by dsimp only [sm]; linarith))
      fun hpos hsmall ↦ by
        obtain ⟨z, hz, hgz⟩ := exists_eq_ballSup hg_cont hρm_nn
        rw [← hgz] at hpos ⊢
        exact hC₁ x₀ hr (hρ_ge m) hlt (hρ_lt (m + 1)) hδh hh_cd hh_adm hh_not hh_np z hz hpos
          hsmall
    rw [hpow_eq] at hraw
    have hmul_c : C₁ * ((2 : ℝ) ^ (N + 1)) ^ N * ((2 : ℝ) ^ N * (2 : ℝ) ^ (N * m)) * I =
        C₂ * (2 : ℝ) ^ N * (2 : ℝ) ^ (N * m) * I := by dsimp only [C₂]; ring
    linarith only [hraw, hmul_c]
  have hind : ∀ m : ℕ,
      ballSup g x₀ r ≤ θ ^ m * ballSup g x₀ (ρ m) +
        (C₂ * (2 : ℝ) ^ N * I + r ^ 2 * δ_h) * ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ i := by
    intro m
    induction m with
    | zero =>
      have hρ0 : ρ 0 = r := by dsimp only [ρ]; norm_num
      simp [hρ0]
    | succ m ih =>
      have hsm := hstep_m m
      have hmul := mul_le_mul_of_nonneg_left hsm (pow_nonneg hθ_nn m)
      have hterm1 : θ ^ m * (θ * ballSup g x₀ (ρ (m + 1))) =
          θ ^ (m + 1) * ballSup g x₀ (ρ (m + 1)) := by rw [pow_succ]; ring
      have hterm2 : θ ^ m * (C₂ * (2 : ℝ) ^ N * (2 : ℝ) ^ (N * m) * I) =
          (C₂ * (2 : ℝ) ^ N * I) * (1 / 2 : ℝ) ^ m := by
        calc θ ^ m * (C₂ * (2 : ℝ) ^ N * (2 : ℝ) ^ (N * m) * I)
            = (C₂ * (2 : ℝ) ^ N * I) * (θ ^ m * ((2 : ℝ) ^ N) ^ m) := by rw [← pow_mul]; ring
          _ = (C₂ * (2 : ℝ) ^ N * I) * (θ * (2 : ℝ) ^ N) ^ m := by rw [← mul_pow]
          _ = (C₂ * (2 : ℝ) ^ N * I) * (1 / 2 : ℝ) ^ m := by rw [hθ2]
      have hterm3 : θ ^ m * (r ^ 2 * δ_h) ≤ (1 / 2 : ℝ) ^ m * (r ^ 2 * δ_h) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hθ_nn hθ_le_half m)
          (mul_nonneg (sq_nonneg r) hδh)
      rw [Finset.sum_range_succ, mul_add]
      have hdist : θ ^ m * (θ * ballSup g x₀ (ρ (m + 1)) +
            C₂ * (2 : ℝ) ^ N * (2 : ℝ) ^ (N * m) * I + r ^ 2 * δ_h) =
          θ ^ m * (θ * ballSup g x₀ (ρ (m + 1))) +
            θ ^ m * (C₂ * (2 : ℝ) ^ N * (2 : ℝ) ^ (N * m) * I) +
            θ ^ m * (r ^ 2 * δ_h) := by ring
      linarith only [ih, hmul, hdist, hterm1, hterm2, hterm3]
  set M_top : ℝ := ballSup g x₀ (2 * r)
  have hall : ∀ m : ℕ,
      ballSup g x₀ r ≤ θ ^ m * M_top + (C_LMP * I + 2 * r ^ 2 * δ_h) := fun m ↦ by
    have hm1 := hind m
    have hmono : ballSup g x₀ (ρ m) ≤ M_top :=
      ballSup_mono hg_cont (hr.le.trans (hρ_ge m)) (hρ_lt m).le
    have hpow_le : θ ^ m * ballSup g x₀ (ρ m) ≤ θ ^ m * M_top :=
      mul_le_mul_of_nonneg_left hmono (pow_nonneg hθ_nn m)
    have hsum_le : (C₂ * (2 : ℝ) ^ N * I + r ^ 2 * δ_h) *
          ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ i ≤
        (C₂ * (2 : ℝ) ^ N * I + r ^ 2 * δ_h) * 2 :=
      mul_le_mul_of_nonneg_left (geom_sum_half_le_two m) (by positivity)
    have hCeq : (C₂ * (2 : ℝ) ^ N * I + r ^ 2 * δ_h) * 2 =
        C_LMP * I + 2 * r ^ 2 * δ_h := by dsimp only [C_LMP]; ring
    linarith only [hm1, hpow_le, hsum_le, hCeq]
  have htend : Tendsto (fun m : ℕ ↦ θ ^ m * M_top + (C_LMP * I + 2 * r ^ 2 * δ_h))
      atTop (𝓝 (0 * M_top + (C_LMP * I + 2 * r ^ 2 * δ_h))) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ_nn hθ_lt1).mul tendsto_const_nhds).add
      tendsto_const_nhds
  rw [zero_mul, zero_add] at htend
  have hsup_le : ballSup g x₀ r ≤ C_LMP * I + 2 * r ^ 2 * δ_h :=
    ge_of_tendsto htend (Eventually.of_forall hall)
  exact (le_ballSup hg_cont hx).trans hsup_le

end LocalMaxPrinciple

/-! ### 5. Oscillation Contraction -/

section OscillationContraction

variable {N : ℕ}

private lemma osc_contract_step {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {C_LMP : ℝ}
    (hLMP : ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {r δ_h : ℝ}, 0 < r → 0 ≤ δ_h →
      ∀ {h : EuclideanSpace ℝ (Fin N) → ℝ}, ContDiff ℝ 3 h →
        (∀ x ∈ Metric.ball x₀ (2 * r), IsKAdmissibleMatrix k (euclidHessian h x)) →
        (∀ x ∈ Metric.ball x₀ (2 * r),
          ¬ IsStrictKAdmKW k (euclidHessian h x - δ_h • 1)) →
        (∀ x ∈ Metric.closedBall x₀ (2 * r), h x ≤ 0) →
        ∀ x ∈ Metric.closedBall x₀ r,
          (-h x) ≤ C_LMP * (⨍ y in Metric.ball x₀ (2 * r), (-h y)) + 2 * r ^ 2 * δ_h)
    (hLMP_pos : 0 < C_LMP)
    {x₀ : EuclideanSpace ℝ (Fin N)} {r δ_h : ℝ} (hr : 0 < r) (hδh : 0 ≤ δ_h)
    {h : EuclideanSpace ℝ (Fin N) → ℝ} (hh_cd : ContDiff ℝ 3 h)
    (hh_adm : ∀ x ∈ Metric.ball x₀ (4 * r), IsKAdmissibleMatrix k (euclidHessian h x))
    (hh_not : ∀ x ∈ Metric.ball x₀ (4 * r),
      ¬ IsStrictKAdmKW k (euclidHessian h x - δ_h • 1)) :
    let C_H : ℝ := max (C_LMP * ((3 / 2 : ℝ) ^ N)) 2
    ballOsc (fun x ↦ -h x) x₀ r ≤
      ((C_H - 1) / C_H) * ballOsc (fun x ↦ -h x) x₀ (4 * r) + r ^ 2 * δ_h := by
  intro C_H
  have hCH_ge2 : 2 ≤ C_H := le_max_right _ _
  have hCH_pos : 0 < C_H := by linarith only [hCH_ge2]
  have hCH_ge : C_LMP * ((3 / 2 : ℝ) ^ N) ≤ C_H := le_max_left _ _
  let g : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ -h x
  have hg_cont : Continuous g := hh_cd.continuous.neg
  set m₄ : ℝ := ballInf g x₀ (4 * r)
  set M₄ : ℝ := ballSup g x₀ (4 * r)
  set m₁ : ℝ := ballInf g x₀ r
  set M₁ : ℝ := ballSup g x₀ r
  let h₁ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ h x + m₄
  have hh₁_cd : ContDiff ℝ 3 h₁ := hh_cd.add contDiff_const
  have hh₁_hess : ∀ x, euclidHessian h₁ x = euclidHessian h x := fun x ↦
    euclidHessian_add_const h m₄ x
  have hh₁_np : ∀ x ∈ Metric.closedBall x₀ (4 * r), h₁ x ≤ 0 := fun x hx ↦ by
    have hge : m₄ ≤ g x := ballInf_le hg_cont hx
    dsimp only [h₁, g] at *; linarith only [hge]
  have h2r_sub : Metric.ball x₀ (2 * r) ⊆ Metric.ball x₀ (4 * r) :=
    Metric.ball_subset_ball (by linarith)
  have hcl2_sub : Metric.closedBall x₀ (2 * r) ⊆ Metric.closedBall x₀ (4 * r) :=
    Metric.closedBall_subset_closedBall (by linarith)
  have hneg_h₁ : ∀ x, -h₁ x = g x - m₄ := fun x ↦ by dsimp only [h₁, g]; ring
  have hlmp := fun x hx ↦ hLMP x₀ hr hδh hh₁_cd
    (fun y hy ↦ by rw [hh₁_hess y]; exact hh_adm y (h2r_sub hy))
    (fun y hy ↦ by rw [hh₁_hess y]; exact hh_not y (h2r_sub hy))
    (fun y hy ↦ hh₁_np y (hcl2_sub hy)) x hx
  have hwh := avg_neg_le_inf_of_isKAdmissible hk1 hkN hr (hh₁_cd.of_le (by norm_num)).contDiffOn
    (fun y hy ↦ by rw [hh₁_hess y]; exact hh_adm y hy)
    (fun y hy ↦ hh₁_np y (Metric.ball_subset_closedBall hy))
  obtain ⟨zmax, hzmax, hgmax⟩ := exists_eq_ballSup hg_cont hr.le
  obtain ⟨zmin, hzmin, hgmin⟩ := exists_eq_ballInf hg_cont hr.le
  have h1 : M₁ - m₄ ≤ C_LMP * (⨍ y in Metric.ball x₀ (2 * r), (-h₁ y)) + 2 * r ^ 2 * δ_h := by
    have := hlmp zmax hzmax
    rw [hneg_h₁ zmax, hgmax] at this
    exact this
  have h2 : (⨍ y in Metric.ball x₀ (2 * r), (-h₁ y)) ≤ ((3 / 2 : ℝ) ^ N) * (m₁ - m₄) := by
    have := hwh zmin hzmin
    rwa [hneg_h₁ zmin, hgmin] at this
  have hB_nn : 0 ≤ m₁ - m₄ := sub_nonneg.mpr (ballInf_anti hg_cont hr.le (by linarith))
  have hAB : M₁ - m₄ ≤ C_H * (m₁ - m₄) + 2 * r ^ 2 * δ_h := by
    have hmul := mul_le_mul_of_nonneg_left h2 hLMP_pos.le
    have hC := mul_le_mul_of_nonneg_right hCH_ge hB_nn
    linarith only [h1, hmul, hC]
  have hM₁_le_M₄ : M₁ ≤ M₄ := ballSup_mono hg_cont hr.le (by linarith)
  set A : ℝ := M₁ - m₁
  set B : ℝ := m₁ - m₄
  have h1' : A ≤ (C_H - 1) * B + 2 * r ^ 2 * δ_h := by
    dsimp only [A, B]; linarith only [hAB]
  have h2' : A + B ≤ M₄ - m₄ := by dsimp only [A, B]; linarith only [hM₁_le_M₄]
  have h3' : (C_H - 1) * (A + B) ≤ (C_H - 1) * (M₄ - m₄) :=
    mul_le_mul_of_nonneg_left h2' (by linarith only [hCH_ge2])
  have h4' : C_H * A ≤ (C_H - 1) * (M₄ - m₄) + 2 * r ^ 2 * δ_h := by
    have hcomb : C_H * A = A + (C_H - 1) * (A + B) - (C_H - 1) * B := by ring
    linarith only [h1', h3', hcomb]
  have hdiv : A ≤ ((C_H - 1) / C_H) * (M₄ - m₄) + (2 / C_H) * (r ^ 2 * δ_h) := by
    have hd := mul_le_mul_of_nonneg_left h4' (inv_pos.mpr hCH_pos).le
    rw [← mul_assoc, inv_mul_cancel₀ hCH_pos.ne', one_mul] at hd
    have heq : C_H⁻¹ * ((C_H - 1) * (M₄ - m₄) + 2 * r ^ 2 * δ_h) =
        ((C_H - 1) / C_H) * (M₄ - m₄) + (2 / C_H) * (r ^ 2 * δ_h) := by
      field_simp [hCH_pos.ne']
    linarith only [hd, heq]
  have h2div : 2 / C_H ≤ 1 := (div_le_one hCH_pos).mpr hCH_ge2
  have herr : (2 / C_H) * (r ^ 2 * δ_h) ≤ r ^ 2 * δ_h := by
    calc (2 / C_H) * (r ^ 2 * δ_h) ≤ 1 * (r ^ 2 * δ_h) :=
          mul_le_mul_of_nonneg_right h2div (mul_nonneg (sq_nonneg r) hδh)
      _ = r ^ 2 * δ_h := one_mul _
  change A ≤ ((C_H - 1) / C_H) * (M₄ - m₄) + r ^ 2 * δ_h
  linarith only [hdiv, herr]

/-- **Oscillation contraction for almost-$k$-harmonic functions**: for $1 \le k \le N$, there
exist dimensional constants $\lambda \ge 8$ and $C_0 > 0$ such that for every $x_0$, $R > 0$,
$\delta_h \ge 0$, and $h \in C^3(\mathbb{R}^N)$ with $D^2 h \in \overline{\Gamma}_k$,
$D^2 h - \delta_h I \notin \Gamma_k$ on $B(x_0, R)$, and $h \le 0$ on $\overline{B(x_0, R)}$,
$$\forall y_1, y_2 \in \overline{B(x_0, R / \lambda)},\quad
(-h(y_1)) - (-h(y_2)) \le \frac{1}{2} \fint_{B(x_0, R)} (-h) + C_0 R^2 \delta_h.$$ -/
theorem osc_contract_of_almostKHarmonic (N k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    ∃ (lam C₀ : ℝ), 8 ≤ lam ∧ 0 < C₀ ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {R δ_h : ℝ}, 0 < R → 0 ≤ δ_h →
        ∀ {h : EuclideanSpace ℝ (Fin N) → ℝ}, ContDiff ℝ 3 h →
          (∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix k (euclidHessian h x)) →
          (∀ x ∈ Metric.ball x₀ R,
            ¬ IsStrictKAdmKW k (euclidHessian h x - δ_h • 1)) →
          (∀ x ∈ Metric.closedBall x₀ R, h x ≤ 0) →
          ∀ y₁ ∈ Metric.closedBall x₀ (R / lam), ∀ y₂ ∈ Metric.closedBall x₀ (R / lam),
            (-h y₁) - (-h y₂) ≤
              (1 / 2) * (⨍ x in Metric.ball x₀ R, (-h x)) + C₀ * R ^ 2 * δ_h := by
  obtain ⟨C_LMP, hLMP_pos, hLMP⟩ := sup_neg_le_avg_of_almostKHarmonic N k hk1 hkN
  set C_H : ℝ := max (C_LMP * ((3 / 2 : ℝ) ^ N)) 2
  have hCH_ge2 : 2 ≤ C_H := le_max_right _ _
  have hCH_pos : 0 < C_H := by linarith only [hCH_ge2]
  set γ : ℝ := (C_H - 1) / C_H
  have hγ_nn : 0 ≤ γ := div_nonneg (by linarith only [hCH_ge2]) hCH_pos.le
  have hγ_lt1 : γ < 1 := (div_lt_one hCH_pos).mpr (by linarith only [hCH_ge2])
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one hγ_nn hγ_lt1
  have hε_pos : 0 < 1 / (2 * C_LMP) := by positivity
  obtain ⟨L₀, hL₀⟩ := (Metric.tendsto_atTop.mp htend) (1 / (2 * C_LMP)) hε_pos
  set L : ℕ := max L₀ 1
  have hL_ge1 : 1 ≤ L := le_max_right _ _
  have hγL : γ ^ L ≤ 1 / (2 * C_LMP) := by
    have h1 := hL₀ L (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hγ_nn L)] at h1
    exact h1.le
  have hγL_mul : γ ^ L * C_LMP ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_right hγL hLMP_pos.le
    have h2 : (1 / (2 * C_LMP)) * C_LMP = 1 / 2 := by field_simp [hLMP_pos.ne']
    linarith only [h1, h2]
  set lam : ℝ := 2 * (4 : ℝ) ^ L
  have hlam_ge8 : 8 ≤ lam := by
    have h4 : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) hL_ge1
    dsimp only [lam]; linarith only [h4]
  set C₀ : ℝ := (L : ℝ) + 1
  refine ⟨lam, C₀, hlam_ge8, by positivity, fun x₀ R δ_h hR hδh h hh_cd hh_adm hh_not hh_np
      y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  let g : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ -h x
  have hg_cont : Continuous g := hh_cd.continuous.neg
  have hg_nn : ∀ x ∈ Metric.closedBall x₀ R, 0 ≤ g x := fun x hx ↦ neg_nonneg.mpr (hh_np x hx)
  -- Top LMP bound on `R / 2` (since `2 * (R / 2) = R`).
  have hosc_top : ballOsc g x₀ (R / 2) ≤
      C_LMP * (⨍ x in Metric.ball x₀ R, g x) + R ^ 2 * δ_h := by
    have hhalf_pos : 0 < R / 2 := half_pos hR
    have h2eq : 2 * (R / 2) = R := by ring
    have hsup_le : ballSup g x₀ (R / 2) ≤
        C_LMP * (⨍ x in Metric.ball x₀ R, g x) + (R ^ 2 / 2) * δ_h := by
      refine ballSup_le hhalf_pos.le fun z hz ↦ ?_
      have h1 := hLMP x₀ hhalf_pos hδh hh_cd (by rwa [h2eq]) (by rwa [h2eq]) (by rwa [h2eq]) z hz
      rw [h2eq] at h1
      have hsq : 2 * (R / 2) ^ 2 * δ_h = (R ^ 2 / 2) * δ_h := by ring
      linarith only [h1, hsq]
    have hinf_nn : 0 ≤ ballInf g x₀ (R / 2) :=
      le_ballInf hhalf_pos.le fun z hz ↦
        hg_nn z (Metric.closedBall_subset_closedBall (by linarith) hz)
    have hhalf_le : (R ^ 2 / 2) * δ_h ≤ R ^ 2 * δ_h := by
      have : 0 ≤ R ^ 2 * δ_h := mul_nonneg (sq_nonneg R) hδh
      linarith only [this]
    dsimp only [ballOsc]; linarith only [hsup_le, hinf_nn, hhalf_le]
  -- Iterate oscillation contraction `m` times from `R / 2` down to `(R / 2) / 4 ^ m`.
  have hiter : ∀ m : ℕ,
      ballOsc g x₀ (R / (2 * (4 : ℝ) ^ m)) ≤
        γ ^ m * ballOsc g x₀ (R / 2) + (m : ℝ) * R ^ 2 * δ_h := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      set rm : ℝ := R / (2 * (4 : ℝ) ^ (m + 1))
      have hrm_pos : 0 < rm := by positivity
      have h4rm : 4 * rm = R / (2 * (4 : ℝ) ^ m) := by
        dsimp only [rm]; rw [pow_succ]; field_simp
      have h4rm_le : 4 * rm ≤ R := by
        rw [h4rm]
        have hden : (1 : ℝ) ≤ 2 * (4 : ℝ) ^ m := by
          have : (1 : ℝ) ≤ (4 : ℝ) ^ m := one_le_pow₀ (by norm_num)
          linarith only [this]
        exact div_le_self hR.le hden
      have hsub_R : Metric.ball x₀ (4 * rm) ⊆ Metric.ball x₀ R :=
        Metric.ball_subset_ball h4rm_le
      have hstep := osc_contract_step hk1 hkN hLMP hLMP_pos hrm_pos hδh hh_cd
        (fun x hx ↦ hh_adm x (hsub_R hx)) (fun x hx ↦ hh_not x (hsub_R hx))
      change ballOsc g x₀ rm ≤ γ * ballOsc g x₀ (4 * rm) + rm ^ 2 * δ_h at hstep
      rw [h4rm] at hstep
      have hrm_le_R : rm ≤ R := by linarith only [h4rm_le, hrm_pos]
      have hrm_sq : rm ^ 2 * δ_h ≤ R ^ 2 * δ_h :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hrm_pos.le hrm_le_R 2) hδh
      have hmul := mul_le_mul_of_nonneg_left ih hγ_nn
      have hγ_err : γ * ((m : ℝ) * R ^ 2 * δ_h) ≤ (m : ℝ) * R ^ 2 * δ_h := by
        calc γ * ((m : ℝ) * R ^ 2 * δ_h) ≤ 1 * ((m : ℝ) * R ^ 2 * δ_h) :=
              mul_le_mul_of_nonneg_right hγ_lt1.le (by positivity)
          _ = (m : ℝ) * R ^ 2 * δ_h := one_mul _
      have hpow_eq : γ * (γ ^ m * ballOsc g x₀ (R / 2)) = γ ^ (m + 1) * ballOsc g x₀ (R / 2) := by
        rw [pow_succ']; ring
      have hcast : ((m + 1 : ℕ) : ℝ) * R ^ 2 * δ_h = (m : ℝ) * R ^ 2 * δ_h + R ^ 2 * δ_h := by
        push_cast; ring
      linarith only [hstep, hmul, hγ_err, hrm_sq, hpow_eq, hcast]
  have hL_bd := hiter L
  have hI_nn : 0 ≤ ⨍ x in Metric.ball x₀ R, g x := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
      (setIntegral_nonneg measurableSet_ball fun x hx ↦
        hg_nn x (Metric.ball_subset_closedBall hx))
  have hγL_le1 : γ ^ L ≤ 1 := pow_le_one₀ hγ_nn hγ_lt1.le
  have hosc_final : ballOsc g x₀ (R / lam) ≤
      (1 / 2) * (⨍ x in Metric.ball x₀ R, g x) + C₀ * R ^ 2 * δ_h := by
    have h1 := mul_le_mul_of_nonneg_left hosc_top (pow_nonneg hγ_nn L)
    have h2 : γ ^ L * (C_LMP * (⨍ x in Metric.ball x₀ R, g x)) ≤
        (1 / 2) * (⨍ x in Metric.ball x₀ R, g x) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hγL_mul hI_nn
    have h3 : γ ^ L * (R ^ 2 * δ_h) ≤ R ^ 2 * δ_h := by
      calc γ ^ L * (R ^ 2 * δ_h) ≤ 1 * (R ^ 2 * δ_h) :=
            mul_le_mul_of_nonneg_right hγL_le1 (mul_nonneg (sq_nonneg R) hδh)
        _ = R ^ 2 * δ_h := one_mul _
    have hCeq : C₀ * R ^ 2 * δ_h = (L : ℝ) * R ^ 2 * δ_h + R ^ 2 * δ_h := by
      dsimp only [C₀]; ring
    dsimp only [lam] at *
    linarith only [hL_bd, h1, h2, h3, hCeq]
  have hdiff : (-h y₁) - (-h y₂) ≤ ballOsc g x₀ (R / lam) :=
    sub_le_sub (le_ballSup hg_cont hy₁) (ballInf_le hg_cont hy₂)
  exact hdiff.trans hosc_final

end OscillationContraction

end TauCeti.PDE
