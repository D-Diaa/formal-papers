module

public import PaperLib.Analysis.QuasilinearElliptic.Defs

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Convex.SchauderFixedPoint
import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding
import TauCeti.MeasureTheory.Function.Holder

/-!
# Finite-Dimensional Galerkin Approximation in `D^{1,p}_0(ℝ^N)`

This module establishes the acute-angle Brouwer zero lemma on finite-dimensional Euclidean spaces
and the finite-dimensional Galerkin approximation for divergence-form second-order quasilinear
elliptic operators $-\mathrm{div}\, A(x, u, \nabla u)$ on the homogeneous Sobolev space
$D^{1,p}_0(\mathbb{R}^N)$ ($1 < p < N$, $N \ge 1$):

1. **Acute-angle Brouwer zero lemma** (`exists_zero_of_inner_pos_on_sphere`): continuous vector
   fields on $\mathbb{R}^m$ with $\langle P(y), y \rangle > 0$ on $\partial B(0, R)$ vanish on
   $\overline{B}(0, R)$, proved via Schauder's fixed-point theorem on closed convex balls.
2. **Galerkin approximation on finite-dimensional subspaces** (`exists_galerkin_sol_subspace`):
   existence of $u \in S$ solving $\int_{\mathbb{R}^N} \langle A(x, u, \nabla u), \nabla v \rangle
   = F(v)$ for every $v \in S$ with uniform norm bound
   $\|u\|_{D^{1,p}_0} \le (\|F\| / C_1)^{1/(p-1)} + 1$.

## Main declarations

* `PDE.exists_zero_of_inner_pos_on_sphere`: acute-angle Brouwer zero lemma on finite-dimensional
  Euclidean spaces.
* `PDE.exists_galerkin_sol_subspace`: finite-dimensional Galerkin approximation in
  $D^{1,p}_0(\mathbb{R}^N)$.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace PDE

open TauCeti TauCeti.PDE

/-! ### 1. Acute-Angle Brouwer Zero Lemma -/

section BrouwerZero

/-- Acute-angle Brouwer zero lemma on `EuclideanSpace ℝ (Fin m)`: if `P` is continuous on the
closed ball `closedBall 0 R` (`R > 0`) and `0 < ⟪P y, y⟫_ℝ` on the sphere `‖y‖ = R`, then `P`
vanishes at some point of `closedBall 0 R`. -/
theorem exists_zero_of_inner_pos_on_sphere {m : ℕ} {R : ℝ} (hR : 0 < R)
    {P : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hP_cont : ContinuousOn P (Metric.closedBall 0 R))
    (hP_pos : ∀ y : EuclideanSpace ℝ (Fin m), ‖y‖ = R → 0 < ⟪P y, y⟫_ℝ) :
    ∃ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R, P y = 0 := by
  by_contra hno
  push Not at hno
  let C : Set (EuclideanSpace ℝ (Fin m)) := Metric.closedBall 0 R
  let T : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) := fun y ↦ (-R / ‖P y‖) • P y
  have hT_cont : ContinuousOn T C :=
    (continuousOn_const.div hP_cont.norm fun y hy ↦ norm_ne_zero_iff.mpr (hno y hy)).smul hP_cont
  have hT_norm : ∀ y ∈ C, ‖T y‖ = R := fun y hy ↦ by
    have hPy_pos : 0 < ‖P y‖ := norm_pos_iff.mpr (hno y hy)
    have hneg : -R / ‖P y‖ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hR.le) hPy_pos.le
    dsimp only [T]
    rw [norm_smul, Real.norm_of_nonpos hneg, neg_div, neg_neg, div_mul_cancel₀ R hPy_pos.ne']
  have hTC : MapsTo T C C := fun y hy ↦ by rw [mem_closedBall_zero_iff, hT_norm y hy]
  have hK : IsCompact (closure (T '' C)) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R).of_isClosed_subset isClosed_closure
      (closure_minimal (image_subset_iff.mpr hTC) isClosed_closedBall)
  obtain ⟨y₀, hy₀C, hfp⟩ := TauCeti.schauderFixedPoint_closedConvex_continuousOn
    isClosed_closedBall (convex_closedBall (0 : EuclideanSpace ℝ (Fin m)) R)
    ⟨0, mem_closedBall_self hR.le⟩ hT_cont hTC hK
  have hPy₀_pos : 0 < ⟪P y₀, y₀⟫_ℝ := hP_pos y₀ (by rw [← hfp.eq, hT_norm y₀ hy₀C])
  have hPy₀_norm_pos : 0 < ‖P y₀‖ := norm_pos_iff.mpr (hno y₀ hy₀C)
  have hinner_neg : ⟪P y₀, y₀⟫_ℝ < 0 := by
    calc ⟪P y₀, y₀⟫_ℝ = ⟪P y₀, T y₀⟫_ℝ := by rw [hfp.eq]
      _ = (-R / ‖P y₀‖) * ⟪P y₀, P y₀⟫_ℝ := by dsimp only [T]; rw [real_inner_smul_right]
      _ = (-R / ‖P y₀‖) * ‖P y₀‖ ^ 2 := by rw [real_inner_self_eq_norm_sq]
      _ = -R * ‖P y₀‖ := by field_simp [hPy₀_norm_pos.ne']
      _ < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr hR) hPy₀_norm_pos
  linarith

end BrouwerZero

/-! ### 2. Carathéodory Continuity and Galerkin Approximations in `D^{1,p}_0(ℝ^N)` -/

section Galerkin

variable {N : ℕ}

private abbrev Rn (N : ℕ) := EuclideanSpace ℝ (Fin N)

private abbrev TopRn (N : ℕ) : Opens (Rn N) := ⊤

private abbrev GradLp (N : ℕ) (p : ℝ) :=
  Lp (Rn N) (ENNReal.ofReal p) (volume.restrict ((TopRn N : Opens (Rn N)) : Set (Rn N)))

private abbrev D1p0Top (N : ℕ) (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] :=
  TauCeti.D1p0 volume (TopRn N) (ENNReal.ofReal p)

private lemma holderConjugate_ennreal_ofReal_local {p : ℝ} (hp1 : 1 < p) :
    (ENNReal.ofReal (p / (p - 1))).HolderConjugate (ENNReal.ofReal p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hq0 : 0 < p / (p - 1) := div_pos hp0 hp_sub
  refine ENNReal.holderConjugate_iff.mpr ?_
  rw [← ENNReal.ofReal_inv_of_pos hq0, ← ENNReal.ofReal_inv_of_pos hp0,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    show (p / (p - 1))⁻¹ + p⁻¹ = 1 by field_simp [hp0.ne', hp_sub.ne']; ring, ENNReal.ofReal_one]

private lemma gradLp_memLp {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (u : D1p0Top N p) :
    MemLp ((u : GradLp N p) : Rn N → Rn N) (ENNReal.ofReal p) volume := by
  simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (u : GradLp N p)

private lemma integrable_inner_d1p0 {p C₁ C₂ : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {A : Rn N → ℝ → Rn N → Rn N} (hAc : IsCaratheodoryOp A) (hAp : IsPStructure p C₁ C₂ A)
    {pstar : ℝ≥0∞}
    (hexp : pstar⁻¹ + (finrank ℝ (Rn N) : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹)
    (u v w : D1p0Top N p) :
    Integrable (fun x ↦ ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) x)
      ((v : GradLp N p) x), ((w : GradLp N p) x)⟫_ℝ) volume := by
  simpa only [Opens.coe_top, Measure.restrict_univ, IntegrableOn] using
    hAp.integrable_inner_comp hAc (S := ((TopRn N : Opens (Rn N)) : Set (Rn N)))
      (Lp.aestronglyMeasurable _) (Lp.memLp _) (Lp.memLp _)

private lemma exists_ae_tendsto_dominated_of_tendsto_lp {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp1 : 1 < p)
    {fSeq : ℕ → Lp E (ENNReal.ofReal p) μ} {f : Lp E (ENNReal.ofReal p) μ}
    (hf_tend : Tendsto fSeq atTop (𝓝 f)) :
    ∃ (η : ℕ → ℕ) (G : α → ℝ), StrictMono η ∧ MemLp G (ENNReal.ofReal p) μ ∧ (∀ x, 0 ≤ G x) ∧
      (∀ᵐ x ∂μ, Tendsto (fun k ↦ fSeq (η k) x) atTop (𝓝 (f x))) ∧
      (∀ k, ∀ᵐ x ∂μ, ‖fSeq (η k) x‖ ≤ G x) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hpE_pos : 0 < ENNReal.ofReal p := ENNReal.ofReal_pos.mpr hp0
  have hpE_le1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp1.le
  have hpE_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  let pickN : ℕ → ℕ := fun k ↦
    (Metric.tendsto_atTop.mp hf_tend ((1 / 2 : ℝ) ^ k) (by positivity)).choose
  let η₁ : ℕ → ℕ := Nat.rec (pickN 0) fun k prev ↦ max (prev + 1) (pickN (k + 1))
  have hη₁ : StrictMono η₁ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hη₁_dist : ∀ k : ℕ, dist (fSeq (η₁ k)) f ≤ (1 / 2 : ℝ) ^ k := fun k ↦ by
    have hk_ge : pickN k ≤ η₁ k := by
      cases k with
      | zero => exact le_rfl
      | succ m => exact le_max_right _ _
    exact ((Metric.tendsto_atTop.mp hf_tend ((1 / 2 : ℝ) ^ k) (by positivity)).choose_spec
      (η₁ k) hk_ge).le
  obtain ⟨η₂, hη₂, hae_sub⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hf_tend.comp hη₁.tendsto_atTop)).exists_seq_tendsto_ae
  let η := η₁ ∘ η₂
  have hη : StrictMono η := hη₁.comp hη₂
  have hae : ∀ᵐ x ∂μ, Tendsto (fun k ↦ fSeq (η k) x) atTop (𝓝 (f x)) := hae_sub
  have hd_eLp : ∀ k : ℕ, eLpNorm (fSeq (η k) - f) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := fun k ↦ by
    have h1 : dist (fSeq (η k)) f ≤ (1 / 2 : ℝ) ^ k :=
      (hη₁_dist (η₂ k)).trans (pow_le_pow_of_le_one (by positivity) (by norm_num) (hη₂.id_le k))
    rw [dist_eq_norm, Lp.norm_def] at h1
    exact (ENNReal.ofReal_le_ofReal h1).trans_eq' (ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _))
  let d : ℕ → α → ℝ≥0∞ := fun k x ↦ ‖fSeq (η k) x - f x‖ₑ
  let G_enn : α → ℝ≥0∞ := fun x ↦ ‖f x‖ₑ + ∑' k, d k x
  let S_part : ℕ → α → ℝ≥0∞ := fun K x ↦ ∑ k ∈ Finset.range K, d k x
  have hd_meas : ∀ k, AEMeasurable (d k) μ := fun k ↦
    ((Lp.aestronglyMeasurable (fSeq (η k))).sub (Lp.aestronglyMeasurable f)).eNorm
  have hgeom : ∀ K : ℕ, ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k = 2 - 2 * (1 / 2 : ℝ) ^ K :=
    fun K ↦ by
      induction K with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  have hSpart_le : ∀ K : ℕ, ∫⁻ x, (S_part K x) ^ p ∂μ ≤ ENNReal.ofReal (2 ^ p) := fun K ↦ by
    let g_sum : α → ℝ := fun x ↦ ∑ k ∈ Finset.range K, ‖fSeq (η k) x - f x‖
    have htri : eLpNorm g_sum (ENNReal.ofReal p) μ ≤
        ∑ k ∈ Finset.range K, eLpNorm (fun x ↦ ‖fSeq (η k) x - f x‖) (ENNReal.ofReal p) μ := by
      have h_eq : g_sum = ∑ k ∈ Finset.range K, fun x ↦ ‖fSeq (η k) x - f x‖ := by
        ext x; simp [g_sum]
      rw [h_eq]
      exact eLpNorm_sum_le hpE_le1
    have hsum_le : ∑ k ∈ Finset.range K,
        eLpNorm (fun x ↦ ‖fSeq (η k) x - f x‖) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal 2 := by
      have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K := by positivity
      calc _ ≤ ∑ k ∈ Finset.range K, ENNReal.ofReal ((1 / 2 : ℝ) ^ k) :=
            Finset.sum_le_sum fun k _ ↦ by
              rw [eLpNorm_norm (fun x ↦ fSeq (η k) x - f x)]
              · exact (eLpNorm_congr_ae (Lp.coeFn_sub _ _).symm).trans_le (hd_eLp k)
              · exact (Lp.aestronglyMeasurable (fSeq (η k))).sub (Lp.aestronglyMeasurable f)
        _ = ENNReal.ofReal (∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k) :=
            (ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity).symm
        _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal (by rw [hgeom]; linarith)
    have hg_eLp : eLpNorm g_sum (ENNReal.ofReal p) μ ≤ ENNReal.ofReal 2 := htri.trans hsum_le
    have hpow := ENNReal.rpow_le_rpow hg_eLp hp0.le
    have hpow_eq := eLpNorm_eq_lintegral_rpow_eNorm_toReal hpE_pos.ne' hpE_top
      (Finset.aestronglyMeasurable_fun_sum (Finset.range K) fun k _ ↦
        ((Lp.aestronglyMeasurable (fSeq (η k))).sub (Lp.aestronglyMeasurable f)).norm)
    simp only [Pi.sub_apply] at hpow_eq
    dsimp only [g_sum] at hpow
    rw [hpow_eq,
      ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one, ENNReal.ofReal_rpow_of_nonneg zero_le_two hp0.le] at hpow
    refine (lintegral_mono fun x ↦ ?_).trans hpow
    refine ENNReal.rpow_le_rpow ?_ hp0.le
    dsimp only [S_part, d, g_sum]
    rw [← ofReal_norm, Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ norm_nonneg _),
      ENNReal.ofReal_sum_of_nonneg fun k _ ↦ norm_nonneg _]
    exact Finset.sum_le_sum fun k _ ↦ by rw [ofReal_norm]
  have htsum_lin : ∫⁻ x, (∑' k, d k x) ^ p ∂μ ≤ ENNReal.ofReal (2 ^ p) := by
    have hlim : ∀ x, Tendsto (fun K ↦ (S_part K x) ^ p) atTop (𝓝 ((∑' k, d k x) ^ p)) := fun x ↦
      (ENNReal.continuous_rpow_const.tendsto _).comp
        (ENNReal.tendsto_nat_tsum fun k ↦ d k x)
    calc ∫⁻ x, (∑' k, d k x) ^ p ∂μ
        = ∫⁻ x, liminf (fun K ↦ (S_part K x) ^ p) atTop ∂μ :=
          lintegral_congr fun x ↦ (hlim x).liminf_eq.symm
      _ ≤ liminf (fun K ↦ ∫⁻ x, (S_part K x) ^ p ∂μ) atTop :=
          lintegral_liminf_le' fun K ↦ (Finset.aemeasurable_fun_sum (Finset.range K)
            fun k _ ↦ hd_meas k).pow_const p
      _ ≤ ENNReal.ofReal (2 ^ p) :=
          liminf_le_of_frequently_le' (Eventually.of_forall hSpart_le).frequently
  have hG_lin : ∫⁻ x, (G_enn x) ^ p ∂μ < ⊤ := by
    have hf_lin : ∫⁻ x, ‖f x‖ₑ ^ p ∂μ < ⊤ := by
      have hf_int := (Lp.memLp f).integrable_norm_rpow hpE_pos.ne' hpE_top
      rw [ENNReal.toReal_ofReal hp0.le] at hf_int
      calc ∫⁻ x, ‖f x‖ₑ ^ p ∂μ
          = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ p) ∂μ := lintegral_congr fun x ↦ by
              rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
        _ = ENNReal.ofReal (∫ x, ‖f x‖ ^ p ∂μ) :=
              (ofReal_integral_eq_lintegral_ofReal hf_int
                (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)).symm
        _ < ⊤ := ENNReal.ofReal_lt_top
    have hpt : ∀ x, (G_enn x) ^ p ≤ ENNReal.ofReal (2 ^ p) * (‖f x‖ₑ ^ p + (∑' k, d k x) ^ p) :=
      fun x ↦ by
        calc (‖f x‖ₑ + ∑' k, d k x) ^ p
            ≤ (2 * max ‖f x‖ₑ (∑' k, d k x)) ^ p :=
              ENNReal.rpow_le_rpow (by
                rw [two_mul (max ‖f x‖ₑ (∑' k, d k x))]
                exact add_le_add (le_max_left _ _) (le_max_right _ _)) hp0.le
          _ = (2 : ℝ≥0∞) ^ p * (max ‖f x‖ₑ (∑' k, d k x)) ^ p :=
              ENNReal.mul_rpow_of_nonneg _ _ hp0.le
          _ ≤ ENNReal.ofReal (2 ^ p) * (‖f x‖ₑ ^ p + (∑' k, d k x) ^ p) := by
              rw [← ENNReal.ofReal_rpow_of_nonneg zero_le_two hp0.le, ENNReal.ofReal_ofNat]
              gcongr
              rcases le_total ‖f x‖ₑ (∑' k, d k x) with h | h
              · rw [max_eq_right h]; exact le_add_self
              · rw [max_eq_left h]; exact le_self_add
    calc ∫⁻ x, (G_enn x) ^ p ∂μ
        ≤ ∫⁻ x, ENNReal.ofReal (2 ^ p) * (‖f x‖ₑ ^ p + (∑' k, d k x) ^ p) ∂μ := lintegral_mono hpt
      _ = ENNReal.ofReal (2 ^ p) * ((∫⁻ x, ‖f x‖ₑ ^ p ∂μ) + ∫⁻ x, (∑' k, d k x) ^ p ∂μ) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_left' ((Lp.aestronglyMeasurable f).eNorm.pow_const p)]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr
          ⟨hf_lin, htsum_lin.trans_lt ENNReal.ofReal_lt_top⟩)
  have hG_meas : AEMeasurable G_enn μ :=
    (Lp.aestronglyMeasurable f).eNorm.add (AEMeasurable.tsum hd_meas)
  have hG_ne_top : ∀ᵐ x ∂μ, G_enn x ≠ ⊤ := by
    filter_upwards [ae_lt_top' (hG_meas.pow_const p) hG_lin.ne] with x hx htop
    rw [htop, ENNReal.top_rpow_of_pos hp0] at hx
    exact lt_irrefl ⊤ hx
  let G : α → ℝ := fun x ↦ (G_enn x).toReal
  have hG_memLp : MemLp G (ENNReal.ofReal p) μ := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hpE_pos.ne' hpE_top
      hG_meas.ennreal_toReal.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
    have hle : ∫⁻ x, ‖G x‖ₑ ^ p ∂μ ≤ ∫⁻ x, (G_enn x) ^ p ∂μ := lintegral_mono fun x ↦ by
      refine ENNReal.rpow_le_rpow ?_ hp0.le
      rw [← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le
    exact (ENNReal.rpow_le_rpow hle (one_div_nonneg.mpr hp0.le)).trans_lt
      (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp0.le) hG_lin.ne)
  refine ⟨η, G, hη, hG_memLp, fun _ ↦ ENNReal.toReal_nonneg, hae, fun k ↦ ?_⟩
  filter_upwards [hG_ne_top] with x hx_top
  have htri : ‖fSeq (η k) x‖ₑ ≤ G_enn x := by
    calc ‖fSeq (η k) x‖ₑ ≤ ‖f x‖ₑ + ‖fSeq (η k) x - f x‖ₑ := by
          simpa only [← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)] using
            ENNReal.ofReal_le_ofReal (norm_le_insert' (fSeq (η k) x) (f x))
      _ ≤ ‖f x‖ₑ + ∑' j, d j x := add_le_add le_rfl (le_tsum (fun j ↦ d j x) k)
  have hfin : ‖fSeq (η k) x‖ = (‖fSeq (η k) x‖ₑ).toReal := by
    rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)]
  rw [hfin]
  exact ENNReal.toReal_mono hx_top htri

private lemma fact_one_le_pstar_of_exp {p : ℝ} (hp1 : 1 < p)
    {pstar : ℝ≥0∞}
    (hexp : pstar⁻¹ + (finrank ℝ (Rn N) : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹) :
    Fact (1 ≤ pstar) := ⟨by
  have h1 : pstar⁻¹ ≤ (ENNReal.ofReal p)⁻¹ := by rw [← hexp]; exact le_self_add
  have h2 : (ENNReal.ofReal p)⁻¹ ≤ 1 :=
    ENNReal.inv_le_one.mpr (ENNReal.one_le_ofReal.mpr hp1.le)
  exact ENNReal.inv_le_one.mp (h1.trans h2)⟩

private lemma tendsto_integral_inner_caratheodory_of_tendsto
    {p C₁ C₂ : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp1 : 1 < p)
    {A : Rn N → ℝ → Rn N → Rn N} (hAc : IsCaratheodoryOp A) (hAp : IsPStructure p C₁ C₂ A)
    {pstar : ℝ≥0∞} (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ (Rn N) : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹)
    {uSeq : ℕ → D1p0Top N p} {u v : D1p0Top N p} (hu_tend : Tendsto uSeq atTop (𝓝 u)) :
    Tendsto (fun n ↦ ∫ x, ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp (uSeq n) : Rn N → ℝ) x)
        ((uSeq n : GradLp N p) x), ((v : GradLp N p) x)⟫_ℝ ∂volume) atTop
      (𝓝 (∫ x, ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) x)
        ((u : GradLp N p) x), ((v : GradLp N p) x)⟫_ℝ ∂volume)) := by
  let _ := hpstar
  have : Fact (1 ≤ pstar) := fact_one_le_pstar_of_exp hp1 hexp
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hq0 : 0 < p / (p - 1) := div_pos hp0 hp_sub
  have hconj : (ENNReal.ofReal (p / (p - 1))).HolderConjugate (ENNReal.ofReal p) :=
    holderConjugate_ennreal_ofReal_local hp1
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hno
  push Not at hno
  let badN : ℕ → ℕ := Nat.rec (hno 0).choose fun k prev ↦ (hno (prev + 1)).choose
  have hbad_gt : ∀ k, k ≤ badN k := fun k ↦ by
    induction k with
    | zero => exact Nat.zero_le _
    | succ m ih =>
        have h1 : m + 1 ≤ badN m + 1 := Nat.succ_le_succ ih
        exact h1.trans (hno (badN m + 1)).choose_spec.1
  have hφ : StrictMono badN := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hno (badN k + 1)).choose_spec.1
  have hbad_far : ∀ k, ε ≤ dist (∫ x, ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp
      (uSeq (badN k)) : Rn N → ℝ) x) ((uSeq (badN k) : GradLp N p) x),
      ((v : GradLp N p) x)⟫_ℝ ∂volume)
      (∫ x, ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) x)
        ((u : GradLp N p) x), ((v : GradLp N p) x)⟫_ℝ ∂volume) := fun k ↦ by
    cases k with
    | zero => exact (hno 0).choose_spec.2
    | succ m => exact (hno (badN m + 1)).choose_spec.2
  have hgrad_lp : Tendsto (fun n ↦ (uSeq (badN n) : GradLp N p)) atTop (𝓝 (u : GradLp N p)) :=
    (continuous_subtype_val.tendsto u).comp (hu_tend.comp hφ.tendsto_atTop)
  have hemb_lp : Tendsto (fun n ↦ TauCeti.D1p0.sobolevEmbeddingL hexp (uSeq (badN n)))
      atTop (𝓝 (TauCeti.D1p0.sobolevEmbeddingL hexp u)) :=
    ((TauCeti.D1p0.sobolevEmbeddingL hexp).continuous.tendsto u).comp
      (hu_tend.comp hφ.tendsto_atTop)
  obtain ⟨η₁, G, hη₁, hG_memLp_res, hG_nn, hae_grad_res, hG_dom_res⟩ :=
    exists_ae_tendsto_dominated_of_tendsto_lp hp1 hgrad_lp
  obtain ⟨η₂, hη₂, hae_emb_res⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hemb_lp.comp hη₁.tendsto_atTop)).exists_seq_tendsto_ae
  have hae_grad : ∀ᵐ x ∂volume, Tendsto (fun k ↦ ((uSeq (badN (η₁ k)) : GradLp N p) x))
      atTop (𝓝 ((u : GradLp N p) x)) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hae_grad_res
  have hae_emb : ∀ᵐ x ∂volume, Tendsto (fun i ↦ (TauCeti.D1p0.sobolevEmbeddingL hexp
      (uSeq (badN (η₁ (η₂ i)))) : Rn N → ℝ) x) atTop
      (𝓝 ((TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) x)) := by
    have h : ∀ᵐ x ∂volume.restrict Set.univ, Tendsto (fun i ↦ (TauCeti.D1p0.sobolevEmbeddingL hexp
        (uSeq (badN (η₁ (η₂ i)))) : Rn N → ℝ) x) atTop
        (𝓝 ((TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) x)) := hae_emb_res
    rwa [Measure.restrict_univ] at h
  have hG_memLp : MemLp G (ENNReal.ofReal p) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hG_memLp_res
  have hG_dom : ∀ k, ∀ᵐ x ∂volume, ‖((uSeq (badN (η₁ k)) : GradLp N p) x)‖ ≤ G x := fun k ↦ by
    have h := hG_dom_res k
    simpa only [Opens.coe_top, Measure.restrict_univ] using h
  let η := η₁ ∘ η₂
  have hGp_memLp : MemLp (fun x ↦ C₂ * G x ^ (p - 1)) (ENNReal.ofReal (p / (p - 1))) volume := by
    have hpow_m : AEStronglyMeasurable (fun x ↦ G x ^ (p - 1)) volume :=
      (hG_memLp.aestronglyMeasurable.aemeasurable.pow_const (p - 1)).aestronglyMeasurable
    have hmeas : AEStronglyMeasurable (fun x ↦ C₂ * G x ^ (p - 1)) volume := hpow_m.const_mul C₂
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top hmeas, ENNReal.toReal_ofReal hq0.le]
    have hG_int : Integrable (fun x ↦ ‖G x‖ ^ p) volume := by
      simpa [ENNReal.toReal_ofReal hp0.le] using
        hG_memLp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    have hpt : ∀ x, ‖C₂ * G x ^ (p - 1)‖ₑ ^ (p / (p - 1)) ≤
        ENNReal.ofReal (C₂ ^ (p / (p - 1))) * ENNReal.ofReal (‖G x‖ ^ p) := fun x ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hAp.2.1.le _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.norm_of_nonneg (mul_nonneg hAp.2.1.le (Real.rpow_nonneg (hG_nn x) _)),
        Real.mul_rpow hAp.2.1.le (Real.rpow_nonneg (hG_nn x) _),
        ← Real.rpow_mul (hG_nn x), mul_div_cancel₀ _ hp_sub.ne', Real.norm_of_nonneg (hG_nn x)]
    have hfin : ∫⁻ x, ‖C₂ * G x ^ (p - 1)‖ₑ ^ (p / (p - 1)) ∂volume < ⊤ := by
      calc _ ≤ ∫⁻ x, ENNReal.ofReal (C₂ ^ (p / (p - 1))) * ENNReal.ofReal (‖G x‖ ^ p) ∂volume :=
            lintegral_mono hpt
        _ = ENNReal.ofReal (C₂ ^ (p / (p - 1))) * ENNReal.ofReal (∫ x, ‖G x‖ ^ p ∂volume) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              ← ofReal_integral_eq_lintegral_ofReal hG_int
                (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq0.le) hfin.ne
  have hsub_tend : Tendsto (fun k ↦ ∫ x, ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp
      (uSeq (badN (η k))) : Rn N → ℝ) x) ((uSeq (badN (η k)) : GradLp N p) x),
      ((v : GradLp N p) x)⟫_ℝ ∂volume) atTop
      (𝓝 (∫ x, ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) x)
        ((u : GradLp N p) x), ((v : GradLp N p) x)⟫_ℝ ∂volume)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ (C₂ * G x ^ (p - 1)) * ‖((v : GradLp N p) x)‖)
      (fun k ↦ (integrable_inner_d1p0 hAc hAp hexp (uSeq (badN (η k))) (uSeq (badN (η k)))
        v).aestronglyMeasurable)
      (hGp_memLp.integrable_mul (gradLp_memLp v).norm) (fun k ↦ ?_) ?_
    · filter_upwards [hAp.2.2.2, hG_dom (η₂ k)] with x hx hle
      rw [Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact (hx _ _).2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hle hp_sub.le) hAp.2.1.le)
    · filter_upwards [hAc.2, hae_grad, hae_emb] with x hcont hg he
      have hpair : Tendsto (fun k ↦
          (((TauCeti.D1p0.sobolevEmbeddingL hexp (uSeq (badN (η k))) : Rn N → ℝ) x),
            ((uSeq (badN (η k)) : GradLp N p) x))) atTop
          (𝓝 (((TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) x),
            ((u : GradLp N p) x))) := by
        rw [nhds_prod_eq]
        exact he.prodMk (hg.comp hη₂.tendsto_atTop)
      exact ((hcont.tendsto _).comp hpair).inner tendsto_const_nhds
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hsub_tend ε hε
  exact not_lt_of_ge (hbad_far (η K)) (hK K le_rfl)

private def galerkinCoordToSub {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : Submodule ℝ V) [FiniteDimensional ℝ S] :
    Rn (Module.finrank ℝ S) →L[ℝ] S :=
  ∑ i : Fin (Module.finrank ℝ S),
    (PiLp.proj 2 (fun _ : Fin (Module.finrank ℝ S) ↦ ℝ) i).smulRight (Module.finBasis ℝ S i)

private lemma galerkinCoordToSub_apply_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : Submodule ℝ V) [FiniteDimensional ℝ S]
    (y : Rn (Module.finrank ℝ S)) :
    (galerkinCoordToSub S y : V) =
      ∑ i : Fin (Module.finrank ℝ S), y i • (Module.finBasis ℝ S i : V) := by
  dsimp only [galerkinCoordToSub]
  rw [sum_apply]
  change S.subtype (∑ i, ((PiLp.proj 2 (fun _ : Fin (Module.finrank ℝ S) ↦ ℝ) i).smulRight
    (Module.finBasis ℝ S i)) y) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [PiLp.proj_apply]

private lemma exists_galerkin_coord_norm_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : Submodule ℝ V) [FiniteDimensional ℝ S] :
    ∃ C_eq : ℝ, 0 ≤ C_eq ∧
      ∀ y : Rn (Module.finrank ℝ S), ‖y‖ ≤ C_eq * ‖(galerkinCoordToSub S y : V)‖ := by
  let b := Module.finBasis ℝ S
  let e : S ≃ₗ[ℝ] Rn (Module.finrank ℝ S) :=
    b.equivFun.trans (WithLp.linearEquiv 2 ℝ (Fin (Module.finrank ℝ S) → ℝ)).symm
  let eCLM : S →L[ℝ] Rn (Module.finrank ℝ S) := e.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨‖eCLM‖, norm_nonneg eCLM, fun y ↦ ?_⟩
  have hsymm : galerkinCoordToSub S y = e.symm y := by
    apply Subtype.ext
    rw [galerkinCoordToSub_apply_eq]
    dsimp only [e, LinearEquiv.trans_symm, LinearEquiv.trans_apply]
    change _ = S.subtype
      (b.equivFun.symm ((WithLp.linearEquiv 2 ℝ (Fin (Module.finrank ℝ S) → ℝ)) y))
    rw [b.equivFun_symm_apply, map_sum]
    rfl
  calc ‖y‖ = ‖e (e.symm y)‖ := by rw [e.apply_symm_apply]
    _ = ‖eCLM (e.symm y)‖ := rfl
    _ = ‖eCLM (galerkinCoordToSub S y)‖ := by rw [hsymm]
    _ ≤ ‖eCLM‖ * ‖galerkinCoordToSub S y‖ := eCLM.le_opNorm _
    _ = ‖eCLM‖ * ‖(galerkinCoordToSub S y : V)‖ := by rw [Submodule.norm_coe]

private lemma inner_sum_basis_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : Submodule ℝ V) [FiniteDimensional ℝ S]
    (L : V →ₗ[ℝ] ℝ) (y : Rn (Module.finrank ℝ S)) :
    ⟪WithLp.toLp 2 (fun i : Fin (Module.finrank ℝ S) ↦ L (Module.finBasis ℝ S i : V)), y⟫_ℝ =
      L (galerkinCoordToSub S y : V) := by
  rw [galerkinCoordToSub_apply_eq, map_sum, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, map_smul, smul_eq_mul]

private lemma exists_galerkin_subspace_zero
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : Submodule ℝ V) [FiniteDimensional ℝ S]
    (L : V → V →ₗ[ℝ] ℝ)
    (hL_cont : ∀ w : V, Continuous (fun z : V ↦ L z w))
    {C₁ M_F p : ℝ} (hC1 : 0 < C₁) (hp1 : 1 < p) (hMF : 0 ≤ M_F)
    (hcoerc : ∀ z : V, C₁ * ‖z‖ ^ p - M_F * ‖z‖ ≤ L z z) :
    ∃ u ∈ S, ‖u‖ ≤ (M_F / C₁) ^ (1 / (p - 1)) + 1 ∧ ∀ v ∈ S, L u v = 0 := by
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  let d : ℕ := Module.finrank ℝ S
  let b : Module.Basis (Fin d) ℝ S := Module.finBasis ℝ S
  obtain ⟨C_eq, hC_eq_nn, hy_norm_le⟩ := exists_galerkin_coord_norm_le S
  let P : Rn d → Rn d := fun y ↦
    WithLp.toLp 2 fun i : Fin d ↦ L (galerkinCoordToSub S y : V) (b i : V)
  have hP_cont : Continuous P :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
      (continuous_pi fun i ↦ (hL_cont (b i : V)).comp
        (continuous_subtype_val.comp (galerkinCoordToSub S).continuous))
  set R₀ : ℝ := (M_F / C₁) ^ (1 / (p - 1)) + 1
  have hR₀_pos : 0 < R₀ := add_pos_of_nonneg_of_pos
    (Real.rpow_nonneg (div_nonneg hMF hC1.le) _) zero_lt_one
  set R : ℝ := C_eq * R₀ + 1
  have hR_pos : 0 < R := add_pos_of_nonneg_of_pos (mul_nonneg hC_eq_nn hR₀_pos.le) zero_lt_one
  obtain ⟨y₀, _, hPy₀⟩ := exists_zero_of_inner_pos_on_sphere hR_pos
    hP_cont.continuousOn fun y hy ↦ by
      rw [inner_sum_basis_eq S (L (galerkinCoordToSub S y : V)) y]
      have hz_ge : C_eq * R₀ + 1 ≤ C_eq * ‖(galerkinCoordToSub S y : V)‖ := by
        calc C_eq * R₀ + 1 = R := by dsimp only [R]
          _ = ‖y‖ := hy.symm
          _ ≤ C_eq * ‖(galerkinCoordToSub S y : V)‖ := hy_norm_le y
      have hu_ge : R₀ ≤ ‖(galerkinCoordToSub S y : V)‖ := by
        by_contra hlt; push Not at hlt
        have hmul := mul_le_mul_of_nonneg_left hlt.le hC_eq_nn
        linarith
      have hu_pos : 0 < ‖(galerkinCoordToSub S y : V)‖ := hR₀_pos.trans_le hu_ge
      have hpow_gt : M_F / C₁ < ‖(galerkinCoordToSub S y : V)‖ ^ (p - 1) := by
        have hbase : (M_F / C₁) ^ (1 / (p - 1)) < ‖(galerkinCoordToSub S y : V)‖ := by
          dsimp only [R₀] at hu_ge; linarith
        have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg (div_nonneg hMF hC1.le) _)
          hbase hp_sub
        rwa [← Real.rpow_mul (div_nonneg hMF hC1.le),
          one_div_mul_cancel hp_sub.ne', Real.rpow_one] at h1
      have hmul_gt : M_F < C₁ * ‖(galerkinCoordToSub S y : V)‖ ^ (p - 1) := by
        linarith [(div_lt_iff₀ hC1).mp hpow_gt]
      have hpow_split : ‖(galerkinCoordToSub S y : V)‖ ^ p =
          ‖(galerkinCoordToSub S y : V)‖ ^ (p - 1) * ‖(galerkinCoordToSub S y : V)‖ := by
        rw [← Real.rpow_add_one hu_pos.ne', sub_add_cancel]
      have hstrict : 0 < C₁ * ‖(galerkinCoordToSub S y : V)‖ ^ p -
          M_F * ‖(galerkinCoordToSub S y : V)‖ := by
        rw [hpow_split, ← mul_assoc]
        nlinarith [mul_lt_mul_of_pos_right hmul_gt hu_pos]
      linarith [hcoerc (galerkinCoordToSub S y : V)]
  let u := (galerkinCoordToSub S y₀ : V)
  have hu_bdd : ‖u‖ ≤ R₀ := by
    have h0 : ⟪P y₀, y₀⟫_ℝ = 0 := by rw [hPy₀, inner_zero_left]
    rw [inner_sum_basis_eq S (L u) y₀] at h0
    have hle := hcoerc u
    rw [h0] at hle
    by_cases hu0 : ‖u‖ = 0
    · rw [hu0]; exact hR₀_pos.le
    · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0)
      have hpow_split : ‖u‖ ^ p = ‖u‖ ^ (p - 1) * ‖u‖ := by
        rw [← Real.rpow_add_one hu_pos.ne', sub_add_cancel]
      have h1 : ‖u‖ ^ (p - 1) * C₁ ≤ M_F := by
        have h2 : (C₁ * ‖u‖ ^ (p - 1)) * ‖u‖ ≤ M_F * ‖u‖ := by
          rw [mul_assoc, ← hpow_split]; linarith
        linarith [le_of_mul_le_mul_right h2 hu_pos]
      have h1' : ‖u‖ ^ (p - 1) ≤ M_F / C₁ := (le_div_iff₀ hC1).mpr h1
      have h3 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _)
        h1' (one_div_nonneg.mpr hp_sub.le)
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_sub.ne', Real.rpow_one] at h3
      dsimp only [R₀]; linarith
  refine ⟨u, (galerkinCoordToSub S y₀).2, hu_bdd, fun v hv ↦ ?_⟩
  have hbasis : ∀ i : Fin d, L u (b i : V) = 0 := fun i ↦ by
    have hi := congrArg (fun z : Rn d ↦ z i) hPy₀
    dsimp only [P] at hi
    rw [WithLp.ofLp_toLp, PiLp.zero_apply] at hi
    exact hi
  have hv_decomp : v = ∑ i : Fin d, b.repr ⟨v, hv⟩ i • (b i : V) := by
    have h := congrArg S.subtype (b.sum_repr ⟨v, hv⟩)
    rw [map_sum] at h
    exact h.symm
  rw [hv_decomp, map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, hbasis i, smul_zero]

private lemma integral_inner_lp_add_right {p : ℝ}
    {f : Rn N → Rn N} (hf : MemLp f (ENNReal.ofReal (p / (p - 1))) volume)
    (g₁ g₂ : GradLp N p)
    (hi1 : Integrable (fun x ↦ ⟪f x, (g₁ : Rn N → Rn N) x⟫_ℝ) volume)
    (hi2 : Integrable (fun x ↦ ⟪f x, (g₂ : Rn N → Rn N) x⟫_ℝ) volume) :
    ∫ x, ⟪f x, ((g₁ + g₂ : GradLp N p) : Rn N → Rn N) x⟫_ℝ ∂volume =
      (∫ x, ⟪f x, (g₁ : Rn N → Rn N) x⟫_ℝ ∂volume) +
      ∫ x, ⟪f x, (g₂ : Rn N → Rn N) x⟫_ℝ ∂volume := by
  let _ := hf
  have hadd_ae := Lp.coeFn_add g₁ g₂
  simp only [Opens.coe_top, Measure.restrict_univ] at hadd_ae
  rw [← integral_add hi1 hi2]
  refine integral_congr_ae ?_
  filter_upwards [hadd_ae] with x hx
  rw [hx, Pi.add_apply, inner_add_right]

private lemma integral_inner_lp_smul_right {p : ℝ} (c : ℝ) (f : Rn N → Rn N) (g : GradLp N p) :
    ∫ x, ⟪f x, ((c • g : GradLp N p) : Rn N → Rn N) x⟫_ℝ ∂volume =
      c * ∫ x, ⟪f x, (g : Rn N → Rn N) x⟫_ℝ ∂volume := by
  have hsmul_ae := Lp.coeFn_smul c g
  simp only [Opens.coe_top, Measure.restrict_univ] at hsmul_ae
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hsmul_ae] with x hx
  rw [hx, Pi.smul_apply, real_inner_smul_right]

private def galerkinLinearForm
    {p C₁ C₂ : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {A : Rn N → ℝ → Rn N → Rn N} (hAc : IsCaratheodoryOp A) (hAp : IsPStructure p C₁ C₂ A)
    {pstar : ℝ≥0∞}
    (hexp : pstar⁻¹ + (finrank ℝ (Rn N) : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹)
    (F : StrongDual ℝ (D1p0Top N p)) (z : D1p0Top N p) :
    D1p0Top N p →ₗ[ℝ] ℝ where
  toFun w := (∫ x, ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp z : Rn N → ℝ) x)
    ((z : GradLp N p) x), ((w : GradLp N p) x)⟫_ℝ ∂volume) - F w
  map_add' w₁ w₂ := by
    have hA_mem : MemLp (fun x ↦ A x ((TauCeti.D1p0.sobolevEmbeddingL hexp z : Rn N → ℝ) x)
        ((z : GradLp N p) x)) (ENNReal.ofReal (p / (p - 1))) volume := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        hAp.memLp_comp hAc (S := ((TopRn N : Opens (Rn N)) : Set (Rn N)))
          (Lp.aestronglyMeasurable _) (Lp.memLp _)
    have hint := integral_inner_lp_add_right hA_mem (w₁ : GradLp N p) (w₂ : GradLp N p)
      (integrable_inner_d1p0 hAc hAp hexp z z w₁) (integrable_inner_d1p0 hAc hAp hexp z z w₂)
    change (∫ x, ⟪_, (((w₁ : GradLp N p) + (w₂ : GradLp N p)) x)⟫_ℝ ∂volume) - F (w₁ + w₂) = _
    rw [hint, map_add]; ring
  map_smul' c w := by
    have hint := integral_inner_lp_smul_right c (fun x ↦
      A x ((TauCeti.D1p0.sobolevEmbeddingL hexp z : Rn N → ℝ) x) ((z : GradLp N p) x))
      (w : GradLp N p)
    change (∫ x, ⟪_, ((c • (w : GradLp N p)) x)⟫_ℝ ∂volume) - F (c • w) = _
    rw [RingHom.id_apply, hint, map_smul, smul_eq_mul]; ring

private lemma eLpNorm_toReal_rpow_eq_integral_local {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {p : ℝ} (hp0 : 0 < p) {f : α → E}
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    (eLpNorm f (ENNReal.ofReal p) μ).toReal ^ p = ∫ x, ‖f x‖ ^ p ∂μ := by
  have hpE_pos : 0 < ENNReal.ofReal p := ENNReal.ofReal_pos.mpr hp0
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpE_pos.ne' ENNReal.ofReal_ne_top
      hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le, ← ENNReal.toReal_rpow, ← Real.rpow_mul ENNReal.toReal_nonneg,
    one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hcongr : ∫⁻ x, ‖f x‖ₑ ^ p ∂μ = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ p) ∂μ :=
    lintegral_congr fun x ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  rw [hcongr, integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (hf.aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable]

private lemma galerkin_coercive_bound
    {p C₁ C₂ : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp1 : 1 < p)
    {A : Rn N → ℝ → Rn N → Rn N} (hAc : IsCaratheodoryOp A) (hAp : IsPStructure p C₁ C₂ A)
    {pstar : ℝ≥0∞}
    (hexp : pstar⁻¹ + (finrank ℝ (Rn N) : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹)
    (F : StrongDual ℝ (D1p0Top N p)) (z : D1p0Top N p) :
    C₁ * ‖z‖ ^ p - ‖F‖ * ‖z‖ ≤
      (∫ x, ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp z : Rn N → ℝ) x)
          ((z : GradLp N p) x), ((z : GradLp N p) x)⟫_ℝ ∂volume) - F z := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hz_norm_pow : ‖z‖ ^ p = ∫ x, ‖((z : GradLp N p) x)‖ ^ p ∂volume := by
    rw [← Submodule.norm_coe, Lp.norm_def (z : GradLp N p)]
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      eLpNorm_toReal_rpow_eq_integral_local hp0 (gradLp_memLp z)
  have hint_ge : C₁ * ‖z‖ ^ p ≤ ∫ x, ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp z : Rn N → ℝ) x)
      ((z : GradLp N p) x), ((z : GradLp N p) x)⟫_ℝ ∂volume := by
    rw [hz_norm_pow, ← integral_const_mul]
    have hi := (gradLp_memLp z).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at hi
    refine integral_mono_ae (hi.const_mul C₁) (integrable_inner_d1p0 hAc hAp hexp z z z) ?_
    filter_upwards [hAp.2.2.2] with x hx
    rw [real_inner_comm]
    exact (hx _ _).1
  have hFz : F z ≤ ‖F‖ * ‖z‖ :=
    (Real.norm_eq_abs (F z) ▸ le_abs_self (F z)).trans (F.le_opNorm z)
  linarith

/-- Finite-dimensional Galerkin approximation in `D^{1,p}_0(ℝ^N)` (`1 < p < N`): on any
finite-dimensional subspace `S` of `D^{1,p}_0(ℝ^N)`, there exists `u ∈ S` with uniform bound
`‖u‖ ≤ (‖F‖ / C₁) ^ (1 / (p - 1)) + 1` solving the Galerkin variational system on `S`. -/
theorem exists_galerkin_sol_subspace
    {p C₁ C₂ : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp1 : 1 < p)
    {A : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hAc : IsCaratheodoryOp A) (hAp : IsPStructure p C₁ C₂ A)
    {pstar : ℝ≥0∞} (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹)
    (F : StrongDual ℝ (TauCeti.D1p0 volume (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
      (ENNReal.ofReal p)))
    (S : Submodule ℝ (TauCeti.D1p0 volume (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
      (ENNReal.ofReal p))) [FiniteDimensional ℝ S] :
    ∃ u : TauCeti.D1p0 volume (⊤ : Opens (EuclideanSpace ℝ (Fin N))) (ENNReal.ofReal p),
      u ∈ S ∧ ‖u‖ ≤ (‖F‖ / C₁) ^ (1 / (p - 1)) + 1 ∧
      ∀ v ∈ S, ∫ x, ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp u : EuclideanSpace ℝ (Fin N) → ℝ) x)
        ((u : Lp (EuclideanSpace ℝ (Fin N)) (ENNReal.ofReal p)
          (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) :
            Set (EuclideanSpace ℝ (Fin N))))) x),
        ((v : Lp (EuclideanSpace ℝ (Fin N)) (ENNReal.ofReal p)
          (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) :
            Set (EuclideanSpace ℝ (Fin N))))) x)⟫_ℝ ∂volume = F v := by
  obtain ⟨u, huS, hubdd, hLu⟩ := exists_galerkin_subspace_zero S
    (galerkinLinearForm hAc hAp hexp F)
    (fun w ↦ by
      rw [continuous_iff_seqContinuous]
      intro zSeq z hz
      exact
        (tendsto_integral_inner_caratheodory_of_tendsto hp1 hAc hAp hpstar hexp hz (v := w)).sub
          (tendsto_const_nhds (x := F w)))
    hAp.1 hp1 (norm_nonneg F) (galerkin_coercive_bound hp1 hAc hAp hexp F)
  exact ⟨u, huS, hubdd, fun v hv ↦ sub_eq_zero.mp (hLu v hv)⟩

end Galerkin

end PDE
