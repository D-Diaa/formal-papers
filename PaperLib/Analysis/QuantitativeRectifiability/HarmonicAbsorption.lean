module

public import PaperLib.Analysis.QuantitativeRectifiability.RieszSquareFunction
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Bases
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Harmonic Mean-Value Absorption for Riesz Layer Potentials

This module proves the harmonic absorption inequality transferring $L^2$ off-set Riesz
square-function bounds across Ahlfors–David regular (ADR) sets sharing a measurable subset $G$:

1. **Harmonicity and ball mean-value property**: Using
   `TauCeti.harmonicAt_inner_mul_norm_rpow_neg_finrank`, `HarmonicAt.fderiv_apply`, and
   `HarmonicOnNhd.setIntegral_ball_eq`, every coordinate Riesz derivative kernel
   `MeasureTheory.rieszDerivKernel` is harmonic on $\{0\}^c$ and satisfies the Euclidean ball
   mean-value identity (`MeasureTheory.setIntegral_ball_rieszDerivKernel_sub`). Fubini's theorem
   extends this to $u_G(x) = \int_G \partial_k K_{n,j}(x - y)\,d\mathcal{H}^n(y)$ on every ball
   $B(x, \mathrm{dist}(x, E) / 4)$ (`MeasureTheory.setIntegral_ball_rieszPotential_eq`).
2. **ADR porosity volume bound**: For every $(n, C_F)$-ADR set $F \subseteq \mathbb{R}^{n+1}$
   ($n \ge 1$), every ball $B(x, t/4)$ has $\mathrm{vol}(\{z \in B(x, t/4) : \mathrm{dist}(z, F) <
   \eta t\}) \le C_{\mathrm{por}}(n, C_F)\,\eta\,\mathrm{vol}(B(x, t/4))$
   (`MeasureTheory.volume_ball_inter_infDist_lt_le`).
3. **Harmonic absorption & test-function bound**: Splitting the ball mean value into
   $\{\mathrm{dist}(\cdot, F) \ge \eta t\}$ and $\{\mathrm{dist}(\cdot, F) < \eta t\}$, applying
   Tonelli and self-absorption to truncated weights $\psi_\delta(t) = \min(1, t/\delta)^2$, and
   sending $\delta \downarrow 0$ yields
   $$\int_{E^c} \frac{(\Theta_{j,k}^E(\mathbf{1}_G)(x))^2}{\mathrm{dist}(x, E)}\,dx
     \le C_{\mathrm{harm}}(n, C_F) \int_{F^c}
       \frac{(\Theta_{j,k}^F(\mathbf{1}_G)(z))^2}{\mathrm{dist}(z, F)}\,dz$$
   (`MeasureTheory.exists_lintegral_rieszTheta_indicator_le`), and combining with Theorem 1A
   (`MeasureTheory.exists_lintegral_rieszCancelOp_sq_le`) gives the tent-average test-function bound
   `MeasureTheory.exists_lintegral_tentAvg_indicator_sq_mul_le`.
-/

@[expose] public section

open Set Filter Metric MeasureTheory Measure
open scoped ENNReal NNReal Topology InnerProductSpace

namespace MeasureTheory

/-! ### Section 1: Harmonicity and Ball Mean-Value Property of Riesz Derivative Kernels -/

section HarmonicMeanValue

/-- Every coordinate Riesz derivative kernel `MeasureTheory.rieszDerivKernel n j k` is harmonic
at every nonzero point $z \in \mathbb{R}^{n+1} \setminus \{0\}$. -/
theorem harmonicAt_rieszDerivKernel {n : ℕ} (j k : Fin (n + 1))
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ≠ 0) :
    InnerProductSpace.HarmonicAt (rieszDerivKernel n j k) z := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 :=
    finrank_euclideanSpace_fin
  have hcoord_eq : rieszCoordKernel n j = fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
      ⟪EuclideanSpace.single j (1 : ℝ), y⟫_ℝ *
        ‖y‖ ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) : ℝ)) := by
    ext y
    rw [rieszCoordKernel_eq_mul, hfin, EuclideanSpace.inner_single_left,
      starRingEnd_apply, star_trivial, one_mul, mul_comm]
    congr 2
    push_cast; ring
  have hH_coord : InnerProductSpace.HarmonicAt (rieszCoordKernel n j) z := by
    rw [hcoord_eq]
    exact TauCeti.harmonicAt_inner_mul_norm_rpow_neg_finrank (EuclideanSpace.single j (1 : ℝ)) hz
  have hderiv_eq : rieszDerivKernel n j k =
      fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
        fderiv ℝ (rieszCoordKernel n j) y (EuclideanSpace.single k (1 : ℝ)) := by
    ext y; exact rieszDerivKernel_def n j k y
  rw [hderiv_eq]
  exact hH_coord.fderiv_apply (EuclideanSpace.single k (1 : ℝ))

/-- Ball mean-value identity for the translated kernel $z \mapsto \partial_k K_{n,j}(z - y)$
on any open ball $B(x, R)$ strictly avoiding the singularity $y$. -/
theorem setIntegral_ball_rieszDerivKernel_sub {n : ℕ} (j k : Fin (n + 1))
    {x y : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} (hRlt : R < ‖x - y‖) :
    ∫ z in Metric.ball x R, rieszDerivKernel n j k (z - y) ∂volume =
      volume.real (Metric.ball x R) * rieszDerivKernel n j k (x - y) := by
  have hH : InnerProductSpace.HarmonicOnNhd
      (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ rieszDerivKernel n j k (z - y))
      (Metric.closedBall x R) := by
    have hfun : (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ rieszDerivKernel n j k (z - y)) =
        fun z ↦ rieszDerivKernel n j k (z + (-y)) := by
      ext z; simp [sub_eq_add_neg]
    rw [hfun]
    have hset : Metric.closedBall x R = (fun z ↦ z + (-y)) ⁻¹' Metric.closedBall (x - y) R := by
      ext z; simp [Metric.mem_closedBall, dist_eq_norm, sub_eq_add_neg]
    rw [hset, TauCeti.harmonicOnNhd_comp_add_right_iff (-y)]
    intro w hw
    have hw_ne : w ≠ 0 := by
      intro h0
      rw [h0, Metric.mem_closedBall, dist_zero_left] at hw
      linarith
    exact harmonicAt_rieszDerivKernel j k hw_ne
  simpa [smul_eq_mul] using hH.setIntegral_ball_eq (μ := volume)

/-- Ball mean-value identity for the coordinate Riesz derivative potential of any measurable
bounded subset $G \subseteq E \cap B(y_0, r_0)$ of an $(n, C)$-ADR set $E$. -/
theorem setIntegral_ball_rieszPotential_eq {n : ℕ} (hn : 1 ≤ n) {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    (j k : Fin (n + 1)) {y₀ : EuclideanSpace ℝ (Fin (n + 1))}
    {r₀ : ℝ} (hr₀ : 0 < r₀) {G : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hG_meas : MeasurableSet G) (hGE : G ⊆ E) (hGB : G ⊆ Metric.ball y₀ r₀)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ Eᶜ) :
    let R := Metric.infDist x E / 4
    ∫ z in Metric.ball x R, (∫ y in G, rieszDerivKernel n j k (z - y) ∂μH[n]) ∂volume =
      volume.real (Metric.ball x R) * ∫ y in G, rieszDerivKernel n j k (x - y) ∂μH[n] := by
  intro R
  have ht_pos : 0 < Metric.infDist x E :=
    (hE.isClosed.notMem_iff_infDist_pos hE.nonempty).mp hx
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hG_fin : μH[n] G < ∞ := by
    have hsub : G ⊆ E ∩ Metric.ball y₀ r₀ := Set.subset_inter hGE hGB
    exact (measure_mono hsub).trans_lt
      ((hE.upper_bound_all hn y₀ hr₀).trans_lt ENNReal.ofReal_lt_top)
  have hfin_G : IsFiniteMeasure (μH[n].restrict G) :=
    isFiniteMeasure_restrict.mpr hG_fin.ne
  have hfin_B : IsFiniteMeasure (volume.restrict (Metric.ball x R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hzy_ge : ∀ z ∈ Metric.ball x R, ∀ y ∈ G,
      (3 / 4 : ℝ) * Metric.infDist x E ≤ ‖z - y‖ := fun z hz y hy ↦ by
    have hxy : Metric.infDist x E ≤ dist x y := Metric.infDist_le_dist_of_mem (hGE hy)
    have hzx : dist z x < R := Metric.mem_ball.mp hz
    have htri : dist x y ≤ dist x z + dist z y := dist_triangle x z y
    rw [dist_comm x z] at htri
    rw [← dist_eq_norm]
    dsimp only [R] at hzx
    linarith
  have hprod_int : Integrable (fun p : EuclideanSpace ℝ (Fin (n + 1)) ×
        EuclideanSpace ℝ (Fin (n + 1)) ↦ rieszDerivKernel n j k (p.1 - p.2))
      ((volume.restrict (Metric.ball x R)).prod (μH[n].restrict G)) := by
    have hcont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (n + 1)) ×
          EuclideanSpace ℝ (Fin (n + 1)) ↦ rieszDerivKernel n j k (p.1 - p.2))
        (Metric.ball x R ×ˢ G) :=
      (continuousOn_rieszDerivKernel n j k).comp
        (continuous_fst.sub continuous_snd).continuousOn fun p hp ↦
          norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hzy_ge p.1 hp.1 p.2 hp.2))
    have hmeas_prod : MeasurableSet (Metric.ball x R ×ˢ G) := measurableSet_ball.prod hG_meas
    have hprod_eq : (volume.restrict (Metric.ball x R)).prod (μH[n].restrict G) =
        (volume.prod (μH[n].restrict G)).restrict (Metric.ball x R ×ˢ G) := by
      have hG_idem : (μH[n].restrict G).restrict G = μH[n].restrict G :=
        Measure.restrict_restrict_of_subset Subset.rfl
      conv_lhs => rw [← hG_idem]
      exact Measure.prod_restrict (Metric.ball x R) G
    have haesm : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin (n + 1)) ×
          EuclideanSpace ℝ (Fin (n + 1)) ↦ rieszDerivKernel n j k (p.1 - p.2))
        ((volume.restrict (Metric.ball x R)).prod (μH[n].restrict G)) := by
      rw [hprod_eq]
      exact hcont.aestronglyMeasurable hmeas_prod
    set M_bd : ℝ := ((n : ℝ) + 2) * ((3 / 4 : ℝ) * Metric.infDist x E) ^ (-((n : ℝ) + 1))
    refine Integrable.of_bound haesm M_bd ?_
    have hae_B : ∀ᵐ z ∂(volume.restrict (Metric.ball x R)), z ∈ Metric.ball x R :=
      ae_restrict_mem measurableSet_ball
    have hae_G : ∀ᵐ y ∂(μH[n].restrict G), y ∈ G := ae_restrict_mem hG_meas
    have hae_prod : ∀ᵐ p ∂((volume.restrict (Metric.ball x R)).prod (μH[n].restrict G)),
        p.1 ∈ Metric.ball x R ∧ p.2 ∈ G := by
      rw [hprod_eq]
      exact ae_restrict_mem hmeas_prod
    filter_upwards [hae_prod] with p hp
    have hge := hzy_ge p.1 hp.1 p.2 hp.2
    have hne : p.1 - p.2 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hge)
    rw [Real.norm_eq_abs]
    calc |rieszDerivKernel n j k (p.1 - p.2)|
        ≤ ((n : ℝ) + 2) * ‖p.1 - p.2‖ ^ (-((n : ℝ) + 1)) := abs_rieszDerivKernel_le j k hne
      _ ≤ M_bd := by
          dsimp only [M_bd]
          have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hge
            (by linarith : -((n : ℝ) + 1) ≤ 0)
          gcongr
  rw [← integral_prod _ hprod_int, integral_prod_symm _ hprod_int]
  have hcongr : ∀ y ∈ G,
      ∫ z in Metric.ball x R, rieszDerivKernel n j k (z - y) ∂volume =
        volume.real (Metric.ball x R) * rieszDerivKernel n j k (x - y) := fun y hy ↦ by
    have hxy : Metric.infDist x E ≤ ‖x - y‖ := by
      rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem (hGE hy)
    exact setIntegral_ball_rieszDerivKernel_sub j k (by dsimp only [R]; linarith)
  rw [setIntegral_congr_fun hG_meas hcongr, integral_const_mul]

end HarmonicMeanValue

/-! ### Section 2: ADR Porosity Volume Bound -/

section ADRPorosity

/-- **ADR Porosity Volume Bound**: For any $(n, C_F)$-ADR set $F \subseteq \mathbb{R}^{n+1}$
($n \ge 1$), any $x \in \mathbb{R}^{n+1}$, $t > 0$, and $\eta \in (0, 1/8)$, the $\eta t$-tubular
neighborhood of $F$ inside $B(x, t/4)$ occupies volume at most
$\max(8, 160^{n+1} C_F^2) \, \eta \, \mathrm{vol}(B(x, t/4))$. -/
theorem volume_ball_inter_infDist_lt_le {n : ℕ} (hn : 1 ≤ n) {C_F : ℝ}
    {F : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hF : IsADRegularSetWith n C_F F)
    (x : EuclideanSpace ℝ (Fin (n + 1))) {t η : ℝ} (ht : 0 < t) (hη : 0 < η) (hη8 : η < 1 / 8) :
    volume {z ∈ Metric.ball x (t / 4) | Metric.infDist z F < η * t} ≤
      ENNReal.ofReal (max (8 : ℝ) ((160 : ℝ) ^ (n + 1) * C_F ^ 2) * η) *
        volume (Metric.ball x (t / 4)) := by
  set B_x : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    {z ∈ Metric.ball x (t / 4) | Metric.infDist z F < η * t}
  set C_por : ℝ := max (8 : ℝ) ((160 : ℝ) ^ (n + 1) * C_F ^ 2)
  have hC_F_pos : 0 < C_F := hF.pos_constant
  have hCpor_pos : 0 < C_por := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  set ω : ℝ := √Real.pi ^ (n + 1) / Real.Gamma (((n + 1 : ℕ) : ℝ) / 2 + 1)
  have hω_pos : 0 < ω :=
    div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) (n + 1))
      (Real.Gamma_pos_of_pos (by positivity))
  have hvol_ball (c : EuclideanSpace ℝ (Fin (n + 1))) {r : ℝ} (hr : 0 < r) :
      volume (Metric.ball c r) = ENNReal.ofReal (r ^ (n + 1) * ω) := by
    rw [EuclideanSpace.volume_ball, Fintype.card_fin, ← ENNReal.ofReal_pow hr.le,
      ← ENNReal.ofReal_mul (pow_nonneg hr.le _)]
  have hvol_cball (c : EuclideanSpace ℝ (Fin (n + 1))) {r : ℝ} (hr : 0 < r) :
      volume (Metric.closedBall c r) = ENNReal.ofReal (r ^ (n + 1) * ω) := by
    rw [EuclideanSpace.volume_closedBall, Fintype.card_fin, ← ENNReal.ofReal_pow hr.le,
      ← ENNReal.ofReal_mul (pow_nonneg hr.le _)]
  rcases B_x.eq_empty_or_nonempty with hEmpty | ⟨z₀, hz₀⟩
  · rw [hEmpty, measure_empty]; exact bot_le
  have hηt : η * t < (1 / 8 : ℝ) * t := mul_lt_mul_of_pos_right hη8 ht
  have ⟨w₀, hw₀F, hw₀z₀⟩ : ∃ w₀ ∈ F, dist z₀ w₀ < η * t :=
    (Metric.infDist_lt_iff hF.nonempty).mp hz₀.2
  have hw₀x : dist w₀ x < (3 / 8 : ℝ) * t := by
    have hz₀x : dist z₀ x < t / 4 := Metric.mem_ball.mp hz₀.1
    have htri : dist w₀ x ≤ dist w₀ z₀ + dist z₀ x := dist_triangle w₀ z₀ x
    rw [dist_comm w₀ z₀] at htri; linarith
  by_cases hdiam : ENNReal.ofReal (η * t) ≤ Metric.ediam F
  · set S : Set (EuclideanSpace ℝ (Fin (n + 1))) := F ∩ Metric.ball x ((3 / 8 : ℝ) * t)
    obtain ⟨u, huS, hu_disj, hu_cov⟩ :=
      Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall S id (fun _ ↦ η * t)
        (η * t) (fun _ _ ↦ le_rfl) 4 (by norm_num)
    have hBx_sub : B_x ⊆ ⋃ w ∈ u, Metric.closedBall w (4 * (η * t)) := fun z hz ↦ by
      obtain ⟨w, hwF, hzw⟩ := (Metric.infDist_lt_iff hF.nonempty).mp hz.2
      have hwx : dist w x < (3 / 8 : ℝ) * t := by
        have hzx : dist z x < t / 4 := Metric.mem_ball.mp hz.1
        have htri : dist w x ≤ dist w z + dist z x := dist_triangle w z x
        rw [dist_comm w z] at htri; linarith
      obtain ⟨b, hbu, hsub⟩ := hu_cov w ⟨hwF, hwx⟩
      exact Set.mem_iUnion₂.mpr ⟨b, hbu, hsub (Metric.mem_closedBall.mpr hzw.le)⟩
    have hu_disj_ball : u.PairwiseDisjoint (fun w ↦ Metric.ball w (η * t)) :=
      hu_disj.mono fun _ ↦ Metric.ball_subset_closedBall
    have hu_cnt : u.Countable :=
      hu_disj_ball.countable_of_isOpen (fun _ _ ↦ isOpen_ball)
        (fun w _ ↦ ⟨w, Metric.mem_ball_self (by positivity)⟩)
    have hvol_Bx : volume B_x ≤ ∑' w : u, ENNReal.ofReal ((4 * η * t) ^ (n + 1) * ω) := by
      have h1 : volume B_x ≤ volume (⋃ w : u, Metric.closedBall (w : EuclideanSpace ℝ (Fin (n + 1)))
          (4 * (η * t))) := by
        refine measure_mono (hBx_sub.trans ?_)
        intro z hz
        rcases Set.mem_iUnion₂.mp hz with ⟨w, hw, hzw⟩
        exact Set.mem_iUnion.mpr ⟨⟨w, hw⟩, hzw⟩
      have hcnt_type : Countable u := hu_cnt.to_subtype
      refine h1.trans ((measure_iUnion_le _).trans_eq ?_)
      refine tsum_congr fun w ↦ ?_
      rw [hvol_cball (w : EuclideanSpace ℝ (Fin (n + 1))) (by positivity)]
      congr 1; ring
    have hF_disj : Pairwise (fun w₁ w₂ : u ↦ Disjoint (F ∩ Metric.ball (w₁ : EuclideanSpace ℝ
        (Fin (n + 1))) (η * t)) (F ∩ Metric.ball (w₂ : EuclideanSpace ℝ (Fin (n + 1))) (η * t))) :=
      fun w₁ w₂ hne ↦
        (hu_disj_ball w₁.2 w₂.2 (Subtype.coe_ne_coe.mpr hne)).mono
          Set.inter_subset_right Set.inter_subset_right
    have hF_sub : (⋃ w : u, F ∩ Metric.ball (w : EuclideanSpace ℝ (Fin (n + 1))) (η * t)) ⊆
        F ∩ Metric.ball w₀ t := fun y hy ↦ by
      rcases Set.mem_iUnion.mp hy with ⟨w, hyF, hyw⟩
      refine ⟨hyF, ?_⟩
      rw [Metric.mem_ball] at hyw ⊢
      have hwx : dist (w : EuclideanSpace ℝ (Fin (n + 1))) x < (3 / 8 : ℝ) * t := (huS w.2).2
      have htri1 : dist y w₀ ≤ dist y (w : EuclideanSpace ℝ (Fin (n + 1))) +
          dist (w : EuclideanSpace ℝ (Fin (n + 1))) w₀ := dist_triangle y _ w₀
      have htri2 : dist (w : EuclideanSpace ℝ (Fin (n + 1))) w₀ ≤ dist (w : EuclideanSpace ℝ
          (Fin (n + 1))) x + dist x w₀ := dist_triangle _ x w₀
      rw [dist_comm x w₀] at htri2
      linarith
    have hcnt_type : Countable u := hu_cnt.to_subtype
    have htsum_H : ∑' w : u, μH[n] (F ∩ Metric.ball (w : EuclideanSpace ℝ (Fin (n + 1))) (η * t)) ≤
        ENNReal.ofReal ((10 : ℝ) ^ (n + 1) * C_F * t ^ n) := by
      have hmeas_w (w : u) : MeasurableSet (F ∩ Metric.ball (w : EuclideanSpace ℝ (Fin (n + 1)))
          (η * t)) := hF.isClosed.measurableSet.inter measurableSet_ball
      rw [← measure_iUnion hF_disj hmeas_w]
      exact (measure_mono hF_sub).trans (hF.upper_bound_all hn w₀ ht)
    have hterm_le (w : u) :
        ENNReal.ofReal ((4 * η * t) ^ (n + 1) * ω) ≤
          ENNReal.ofReal ((4 : ℝ) ^ (n + 1) * ω * η * t * C_F) *
            μH[n] (F ∩ Metric.ball (w : EuclideanSpace ℝ (Fin (n + 1))) (η * t)) := by
      have hlow : ENNReal.ofReal (C_F⁻¹ * (η * t) ^ n) ≤
          μH[n] (F ∩ Metric.ball (w : EuclideanSpace ℝ (Fin (n + 1))) (η * t)) :=
        hF.lower_bound (huS w.2).1 (by positivity) hdiam
      calc ENNReal.ofReal ((4 * η * t) ^ (n + 1) * ω)
          = ENNReal.ofReal ((4 : ℝ) ^ (n + 1) * ω * η * t * C_F) *
              ENNReal.ofReal (C_F⁻¹ * (η * t) ^ n) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; rw [mul_assoc 4 η t, mul_pow, pow_succ (η * t) n]; field_simp
        _ ≤ ENNReal.ofReal ((4 : ℝ) ^ (n + 1) * ω * η * t * C_F) *
              μH[n] (F ∩ Metric.ball (w : EuclideanSpace ℝ (Fin (n + 1))) (η * t)) :=
            mul_le_mul_right hlow _
    calc volume B_x
        ≤ ∑' w : u, ENNReal.ofReal ((4 * η * t) ^ (n + 1) * ω) := hvol_Bx
      _ ≤ ∑' w : u, ENNReal.ofReal ((4 : ℝ) ^ (n + 1) * ω * η * t * C_F) *
            μH[n] (F ∩ Metric.ball (w : EuclideanSpace ℝ (Fin (n + 1))) (η * t)) :=
          tsum_le_tsum hterm_le
      _ = ENNReal.ofReal ((4 : ℝ) ^ (n + 1) * ω * η * t * C_F) *
            ∑' w : u, μH[n] (F ∩ Metric.ball (w : EuclideanSpace ℝ (Fin (n + 1))) (η * t)) :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal ((4 : ℝ) ^ (n + 1) * ω * η * t * C_F) *
            ENNReal.ofReal ((10 : ℝ) ^ (n + 1) * C_F * t ^ n) :=
          mul_le_mul_right htsum_H _
      _ ≤ ENNReal.ofReal (C_por * η) * volume (Metric.ball x (t / 4)) := by
          rw [hvol_ball x (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hC_ge : (160 : ℝ) ^ (n + 1) * C_F ^ 2 ≤ C_por := le_max_right _ _
          have hcoeff : (4 : ℝ) ^ (n + 1) * (10 : ℝ) ^ (n + 1) = (160 : ℝ) ^ (n + 1) *
              ((1 / 4 : ℝ) ^ (n + 1)) := by
            rw [← mul_pow, ← mul_pow]; congr 1; norm_num
          calc (4 : ℝ) ^ (n + 1) * ω * η * t * C_F * ((10 : ℝ) ^ (n + 1) * C_F * t ^ n)
              = ((4 : ℝ) ^ (n + 1) * (10 : ℝ) ^ (n + 1)) * C_F ^ 2 * η * (t ^ (n + 1) * ω) := by
                rw [pow_succ t n]; ring
            _ = ((160 : ℝ) ^ (n + 1) * C_F ^ 2) * η * ((t / 4) ^ (n + 1) * ω) := by
                rw [hcoeff, div_eq_mul_inv, mul_pow, inv_eq_one_div]; ring
            _ ≤ C_por * η * ((t / 4) ^ (n + 1) * ω) := by gcongr
  · push Not at hdiam
    have hBx_sub : B_x ⊆ Metric.ball w₀ (2 * η * t) := fun z hz ↦ by
      obtain ⟨w, hwF, hzw⟩ := (Metric.infDist_lt_iff hF.nonempty).mp hz.2
      have hww₀ : dist w w₀ < η * t := by
        have hed : edist w w₀ < ENNReal.ofReal (η * t) :=
          (Metric.edist_le_ediam_of_mem hwF hw₀F).trans_lt hdiam
        rw [edist_dist] at hed
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hed
      rw [Metric.mem_ball]
      exact (dist_triangle z w w₀).trans_lt (by linarith)
    calc volume B_x
        ≤ volume (Metric.ball w₀ (2 * η * t)) := measure_mono hBx_sub
      _ = ENNReal.ofReal ((2 * η * t) ^ (n + 1) * ω) := hvol_ball w₀ (by positivity)
      _ ≤ ENNReal.ofReal (C_por * η) * volume (Metric.ball x (t / 4)) := by
          rw [hvol_ball x (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h8η_le : (8 * η) ^ (n + 1) ≤ 8 * η := by
            rw [pow_succ]
            have h1 : (8 * η) ^ n ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
            nlinarith
          have h8le : (8 : ℝ) ≤ C_por := le_max_left _ _
          calc (2 * η * t) ^ (n + 1) * ω
              = (8 * η) ^ (n + 1) * ((t / 4) ^ (n + 1) * ω) := by
                rw [← mul_assoc, ← mul_pow]; congr 2; ring
            _ ≤ (8 * η) * ((t / 4) ^ (n + 1) * ω) := by gcongr
            _ ≤ C_por * η * ((t / 4) ^ (n + 1) * ω) := by gcongr

end ADRPorosity

/-! ### Section 3: Self-Absorbing Harmonic Integral Inequality and Test-Function Bound -/

section HarmonicAbsorptionMain

/-- Exterior radial integral bound on $\mathbb{R}^{n+1} \setminus B(z_0, r)$ ($n \ge 1$, $r > 0$)
showing finiteness of $\int_{(B(z_0, r))^c} \lVert x - z_0 \rVert^{-(2n+1)} \, dx$. -/
private lemma lintegral_rpow_neg_compl_ball_lt_top (n : ℕ) (hn : 1 ≤ n)
    (z₀ : EuclideanSpace ℝ (Fin (n + 1))) {r : ℝ} (hr : 0 < r) :
    ∫⁻ x in (Metric.ball z₀ r)ᶜ,
        ENNReal.ofReal (‖x - z₀‖ ^ (-((2 * n + 1 : ℕ) : ℝ))) ∂volume < ∞ := by
  set ω : ℝ := √Real.pi ^ (n + 1) / Real.Gamma (((n + 1 : ℕ) : ℝ) / 2 + 1)
  have hω_pos : 0 < ω :=
    div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) (n + 1))
      (Real.Gamma_pos_of_pos (by positivity))
  let A (m : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    Metric.ball z₀ ((2 : ℝ) ^ (m + 1) * r) \ Metric.ball z₀ ((2 : ℝ) ^ m * r)
  have hcov : (Metric.ball z₀ r)ᶜ ⊆ ⋃ m : ℕ, A m := fun x hx ↦ by
    have hge : r ≤ ‖x - z₀‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hfl_pos : 0 < Nat.floor (‖x - z₀‖ / r) := Nat.floor_pos.mpr ((one_le_div hr).mpr hge)
    let m : ℕ := Nat.log 2 (Nat.floor (‖x - z₀‖ / r))
    refine mem_iUnion.mpr ⟨m, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have hlt : ‖x - z₀‖ / r < ((2 ^ (m + 1) : ℕ) : ℝ) :=
        (Nat.lt_floor_add_one _).trans_le
          (by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _)
      have hc : ((2 ^ (m + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (m + 1) := by push_cast; rfl
      rwa [← div_lt_iff₀ hr, ← hc]
    · rw [Metric.mem_ball, dist_eq_norm, not_lt]
      have hle : ((2 ^ m : ℕ) : ℝ) ≤ ‖x - z₀‖ / r :=
        (Nat.cast_le.mpr (Nat.pow_log_le_self 2 hfl_pos.ne')).trans (Nat.floor_le (by positivity))
      have hc : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m := by push_cast; rfl
      rwa [← le_div_iff₀ hr, ← hc]
  have hAm_le (m : ℕ) :
      ∫⁻ x in A m, ENNReal.ofReal (‖x - z₀‖ ^ (-((2 * n + 1 : ℕ) : ℝ))) ∂volume ≤
        ENNReal.ofReal ((2 : ℝ) ^ (n + 1) * ω * r ^ (-(n : ℝ))) *
          (ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ)))) ^ m := by
    have hpt : ∀ x ∈ A m,
        ENNReal.ofReal (‖x - z₀‖ ^ (-((2 * n + 1 : ℕ) : ℝ))) ≤
          ENNReal.ofReal (((2 : ℝ) ^ m * r) ^ (-((2 * n + 1 : ℕ) : ℝ))) := fun x hx ↦ by
      have hlow : (2 : ℝ) ^ m * r ≤ ‖x - z₀‖ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hx.2
      exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_nonpos (by positivity) hlow (neg_nonpos.mpr (Nat.cast_nonneg _)))
    have hvol : volume (A m) ≤ ENNReal.ofReal (((2 : ℝ) ^ (m + 1) * r) ^ (n + 1) * ω) := by
      refine (measure_mono sdiff_subset).trans_eq ?_
      rw [EuclideanSpace.volume_ball, Fintype.card_fin,
        ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine (setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) hpt).trans ?_
    rw [setLIntegral_const]
    refine (mul_le_mul_right hvol _).trans_eq ?_
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.mul_rpow (by positivity) hr.le, mul_pow,
      ← Real.rpow_natCast ((2 : ℝ) ^ (m + 1)) (n + 1), ← Real.rpow_natCast r (n + 1)]
    have h2eq : ((2 : ℝ) ^ m) ^ (-((2 * n + 1 : ℕ) : ℝ)) *
          ((2 : ℝ) ^ (m + 1)) ^ ((n + 1 : ℕ) : ℝ) =
        (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ (-(n : ℝ))) ^ m := by
      rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_natCast (2 : ℝ) (m + 1), ← Real.rpow_mul zero_le_two,
        ← Real.rpow_add zero_lt_two, ← Real.rpow_natCast ((2 : ℝ) ^ (-(n : ℝ))) m,
        ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast (2 : ℝ) (n + 1),
        ← Real.rpow_add zero_lt_two]
      congr 1; push_cast; ring
    have hreq : r ^ (-((2 * n + 1 : ℕ) : ℝ)) * r ^ ((n + 1 : ℕ) : ℝ) = r ^ (-(n : ℝ)) := by
      rw [← Real.rpow_add hr]; congr 1; push_cast; ring
    calc ((2 : ℝ) ^ m) ^ (-((2 * n + 1 : ℕ) : ℝ)) * r ^ (-((2 * n + 1 : ℕ) : ℝ)) *
          (((2 : ℝ) ^ (m + 1)) ^ ((n + 1 : ℕ) : ℝ) * r ^ ((n + 1 : ℕ) : ℝ) * ω)
        = (((2 : ℝ) ^ m) ^ (-((2 * n + 1 : ℕ) : ℝ)) *
            ((2 : ℝ) ^ (m + 1)) ^ ((n + 1 : ℕ) : ℝ)) *
          (r ^ (-((2 * n + 1 : ℕ) : ℝ)) * r ^ ((n + 1 : ℕ) : ℝ)) * ω := by ring
      _ = (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ (-(n : ℝ))) ^ m * r ^ (-(n : ℝ)) * ω := by
          rw [h2eq, hreq]
      _ = (2 : ℝ) ^ (n + 1) * ω * r ^ (-(n : ℝ)) * ((2 : ℝ) ^ (-(n : ℝ))) ^ m := by ring
  have hq_lt : ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ))) < 1 := by
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn)
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hn_pos)
  calc ∫⁻ x in (Metric.ball z₀ r)ᶜ,
        ENNReal.ofReal (‖x - z₀‖ ^ (-((2 * n + 1 : ℕ) : ℝ))) ∂volume
      ≤ ∫⁻ x in ⋃ m : ℕ, A m, ENNReal.ofReal (‖x - z₀‖ ^ (-((2 * n + 1 : ℕ) : ℝ))) ∂volume :=
        lintegral_mono_set hcov
    _ ≤ ∑' m : ℕ, ∫⁻ x in A m, ENNReal.ofReal (‖x - z₀‖ ^ (-((2 * n + 1 : ℕ) : ℝ))) ∂volume :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (n + 1) * ω * r ^ (-(n : ℝ))) *
          (ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ)))) ^ m := tsum_le_tsum hAm_le
    _ = ENNReal.ofReal ((2 : ℝ) ^ (n + 1) * ω * r ^ (-(n : ℝ))) *
          (1 - ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ))))⁻¹ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hq_lt))

/-- **Harmonic Absorption Theorem**: There exists $C_{\mathrm{harm}}(n, C_F) > 0$ such that for
every $(n, C)$-ADR set $E$, every $(n, C_F)$-ADR set $F$, all $j, k \in \mathrm{Fin}(n+1)$, and
every bounded measurable subset $G \subseteq E \cap F \cap B(y_0, r_0)$ ($y_0 \in E, r_0 > 0$),
$$\int_{E^c} \frac{(\Theta_{j,k}^E(\mathbf{1}_G)(x))^2}{\mathrm{dist}(x, E)}\,dx
  \le C_{\mathrm{harm}}(n, C_F)
    \int_{F^c} \frac{(\Theta_{j,k}^F(\mathbf{1}_G)(z))^2}{\mathrm{dist}(z, F)}\,dz.$$ -/
theorem exists_lintegral_rieszTheta_indicator_le (n : ℕ) (hn : 1 ≤ n)
    (C_F : ℝ) :
    ∃ C_harm : ℝ, 0 < C_harm ∧
      ∀ {C : ℝ} {E F : Set (EuclideanSpace ℝ (Fin (n + 1)))},
        IsADRegularSetWith n C E → IsADRegularSetWith n C_F F →
        ∀ (j k : Fin (n + 1)) {y₀ : EuclideanSpace ℝ (Fin (n + 1))}, y₀ ∈ E →
          ∀ {r₀ : ℝ}, 0 < r₀ →
            ∀ {G : Set (EuclideanSpace ℝ (Fin (n + 1)))},
              MeasurableSet G → G ⊆ E → G ⊆ F → G ⊆ Metric.ball y₀ r₀ →
              ∫⁻ x in Eᶜ,
                  ENNReal.ofReal
                    ((rieszTheta n j k E (G.indicator (fun _ ↦ (1 : ℝ))) x) ^ 2 /
                      Metric.infDist x E) ∂volume ≤
                ENNReal.ofReal C_harm *
                  ∫⁻ z in Fᶜ,
                    ENNReal.ofReal
                      ((rieszTheta n j k F (G.indicator (fun _ ↦ (1 : ℝ))) z) ^ 2 /
                        Metric.infDist z F) ∂volume := by
  set C_por : ℝ := max (8 : ℝ) ((160 : ℝ) ^ (n + 1) * C_F ^ 2)
  have hCpor_pos : 0 < C_por := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  set K_geo : ℝ := (4 / 3 : ℝ) ^ 3 * (5 / 3 : ℝ) ^ (n + 1)
  have hKgeo_pos : 0 < K_geo := by dsimp only [K_geo]; positivity
  set η : ℝ := min (1 / 16 : ℝ) (1 / (4 * C_por * K_geo))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη8 : η < 1 / 8 := (min_le_left _ _).trans_lt (by norm_num)
  have hη_abs : 2 * C_por * η * K_geo ≤ 1 / 2 := by
    have hle : η ≤ 1 / (4 * C_por * K_geo) := min_le_right _ _
    calc 2 * C_por * η * K_geo
        ≤ 2 * C_por * (1 / (4 * C_por * K_geo)) * K_geo := by gcongr
      _ = 1 / 2 := by field_simp; ring
  set C_good : ℝ := 2 * η⁻¹ * (5 / 3 : ℝ) ^ (n + 1)
  have hCgood_pos : 0 < C_good := by dsimp only [C_good]; positivity
  set C_harm : ℝ := 2 * C_good
  refine ⟨C_harm, by positivity,
    fun {C} {E} {F} hE hF j k {y₀} hy₀ {r₀} hr₀ {G} hG_meas hGE hGF hGB ↦ ?_⟩
  let b : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := G.indicator (fun _ ↦ (1 : ℝ))
  let u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun x ↦ ∫ y in G, rieszDerivKernel n j k (x - y) ∂μH[n]
  have hG_fin : μH[n] G < ∞ :=
    (measure_mono (Set.subset_inter hGE hGB)).trans_lt
      ((hE.upper_bound_all hn y₀ hr₀).trans_lt ENNReal.ofReal_lt_top)
  have hb_memE : MemLp b 2 (μH[n].restrict E) := by
    refine (memLp_two_iff_integrable_sq
      (measurable_const.indicator hG_meas).aestronglyMeasurable).mpr ?_
    have hsq : (fun y ↦ b y ^ 2) = b := by
      ext y; by_cases hy : y ∈ G <;> simp [b, hy]
    rw [hsq]
    refine (integrable_indicator_iff hG_meas).mpr ?_
    rw [IntegrableOn, Measure.restrict_restrict hG_meas, Set.inter_eq_self_of_subset_left hGE]
    exact integrableOn_const hG_fin.ne
  have hu_E (x : EuclideanSpace ℝ (Fin (n + 1))) :
      rieszTheta n j k E b x = Metric.infDist x E * u x := by
    rw [rieszTheta_def]; congr 1
    have hfun : (fun y ↦ rieszDerivKernel n j k (x - y) * b y) =
        G.indicator (fun y ↦ rieszDerivKernel n j k (x - y)) := by
      ext y; by_cases hy : y ∈ G <;> simp [b, hy]
    rw [hfun, setIntegral_indicator hG_meas, Set.inter_eq_self_of_subset_right hGE]
  have hu_F (z : EuclideanSpace ℝ (Fin (n + 1))) :
      rieszTheta n j k F b z = Metric.infDist z F * u z := by
    rw [rieszTheta_def]; congr 1
    have hfun : (fun y ↦ rieszDerivKernel n j k (z - y) * b y) =
        G.indicator (fun y ↦ rieszDerivKernel n j k (z - y)) := by
      ext y; by_cases hy : y ∈ G <;> simp [b, hy]
    rw [hfun, setIntegral_indicator hG_meas, Set.inter_eq_self_of_subset_right hGF]
  have hu_contE : ContinuousOn u Eᶜ := by
    have hEq : Set.EqOn u (fun x ↦ rieszTheta n j k E b x / Metric.infDist x E) Eᶜ := fun x hx ↦ by
      have ht_pos : 0 < Metric.infDist x E :=
        (hE.isClosed.notMem_iff_infDist_pos hE.nonempty).mp hx
      dsimp only
      rw [hu_E x, mul_div_cancel_left₀ _ ht_pos.ne']
    exact ((hE.continuousOn_rieszTheta hn j k hb_memE).div
      (Metric.continuous_infDist_pt E).continuousOn fun x hx ↦
        ((hE.isClosed.notMem_iff_infDist_pos hE.nonempty).mp hx).ne').congr hEq
  have htheta_sq_E (x : EuclideanSpace ℝ (Fin (n + 1))) (hx : x ∈ Eᶜ) :
      (rieszTheta n j k E b x) ^ 2 / Metric.infDist x E = Metric.infDist x E * u x ^ 2 := by
    have ht_pos : 0 < Metric.infDist x E :=
      (hE.isClosed.notMem_iff_infDist_pos hE.nonempty).mp hx
    rw [hu_E x]; field_simp
  have htheta_sq_F (z : EuclideanSpace ℝ (Fin (n + 1))) (hz : z ∈ Fᶜ) :
      (rieszTheta n j k F b z) ^ 2 / Metric.infDist z F = Metric.infDist z F * u z ^ 2 := by
    have ht_pos : 0 < Metric.infDist z F :=
      (hF.isClosed.notMem_iff_infDist_pos hF.nonempty).mp hz
    rw [hu_F z]; field_simp
  set ω : ℝ := √Real.pi ^ (n + 1) / Real.Gamma (((n + 1 : ℕ) : ℝ) / 2 + 1)
  have hω_pos : 0 < ω :=
    div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) (n + 1))
      (Real.Gamma_pos_of_pos (by positivity))
  have hvol_ball (c : EuclideanSpace ℝ (Fin (n + 1))) {r : ℝ} (hr : 0 < r) :
      volume (Metric.ball c r) = ENNReal.ofReal (r ^ (n + 1) * ω) := by
    rw [EuclideanSpace.volume_ball, Fintype.card_fin, ← ENNReal.ofReal_pow hr.le,
      ← ENNReal.ofReal_mul (pow_nonneg hr.le _)]
  have hvol_real_ball (c : EuclideanSpace ℝ (Fin (n + 1))) {r : ℝ} (hr : 0 < r) :
      volume.real (Metric.ball c r) = r ^ (n + 1) * ω := by
    rw [Measure.real, hvol_ball c hr, ENNReal.toReal_ofReal (by positivity)]
  -- Step 1: Pointwise harmonic split via ball mean value and Cauchy–Schwarz.
  have hu_sq_le (x : EuclideanSpace ℝ (Fin (n + 1))) (hx : x ∈ Eᶜ) :
      ENNReal.ofReal (u x ^ 2) ≤
        ENNReal.ofReal (2 / ((Metric.infDist x E / 4) ^ (n + 1) * ω)) *
          (∫⁻ z in {z ∈ Metric.ball x (Metric.infDist x E / 4) |
              η * Metric.infDist x E ≤ Metric.infDist z F},
            ENNReal.ofReal (u z ^ 2) ∂volume) +
        ENNReal.ofReal (2 * C_por * η / ((Metric.infDist x E / 4) ^ (n + 1) * ω)) *
          (∫⁻ z in Metric.ball x (Metric.infDist x E / 4), ENNReal.ofReal (u z ^ 2) ∂volume) := by
    set t : ℝ := Metric.infDist x E
    have ht_pos : 0 < t := (hE.isClosed.notMem_iff_infDist_pos hE.nonempty).mp hx
    set R : ℝ := t / 4
    have hR_pos : 0 < R := by dsimp only [R]; positivity
    set Gx : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
      {z ∈ Metric.ball x R | η * t ≤ Metric.infDist z F}
    set Bx : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
      {z ∈ Metric.ball x R | Metric.infDist z F < η * t}
    have hGx_meas : MeasurableSet Gx :=
      measurableSet_ball.inter
        (isClosed_le continuous_const (Metric.continuous_infDist_pt F)).measurableSet
    have hBx_meas : MeasurableSet Bx :=
      measurableSet_ball.inter
        (isOpen_lt (Metric.continuous_infDist_pt F) continuous_const).measurableSet
    have hB_sub_Ec : Metric.closedBall x R ⊆ Eᶜ := fun z hz hze ↦ by
      have h1 : t ≤ dist x z := Metric.infDist_le_dist_of_mem hze
      have h2 : dist x z ≤ R := by rw [dist_comm]; exact Metric.mem_closedBall.mp hz
      dsimp only [R] at h2; linarith
    have hu_cont_B : ContinuousOn u (Metric.closedBall x R) := hu_contE.mono hB_sub_Ec
    have hu_int_B : IntegrableOn u (Metric.ball x R) volume :=
      (hu_cont_B.integrableOn_compact (isCompact_closedBall x R)).mono_set
        Metric.ball_subset_closedBall
    have hu_sq_int_B : IntegrableOn (fun z ↦ u z ^ 2) (Metric.ball x R) volume :=
      ((hu_cont_B.pow 2).integrableOn_compact (isCompact_closedBall x R)).mono_set
        Metric.ball_subset_closedBall
    have hmvp := setIntegral_ball_rieszPotential_eq hn hE j k hr₀ hG_meas hGE hGB hx
    change ∫ z in Metric.ball x R, u z ∂volume = volume.real (Metric.ball x R) * u x at hmvp
    have hV_eq : volume.real (Metric.ball x R) = R ^ (n + 1) * ω := hvol_real_ball x hR_pos
    have hV_pos : 0 < volume.real (Metric.ball x R) := by rw [hV_eq]; positivity
    have hunion : Gx ∪ Bx = Metric.ball x R := by
      ext z; simp only [Gx, Bx, mem_union, mem_ofPred_eq]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro h; rcases le_or_gt (η * t) (Metric.infDist z F) with hle | hlt
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr ⟨h, hlt⟩
    have hdisj : Disjoint Gx Bx := Set.disjoint_left.mpr fun z h1 h2 ↦ not_lt.mpr h1.2 h2.2
    have hsplit : volume.real (Metric.ball x R) * u x =
        (∫ z in Gx, u z ∂volume) + ∫ z in Bx, u z ∂volume := by
      rw [← hmvp, ← hunion, setIntegral_union hdisj hBx_meas
        (hu_int_B.mono_set (hunion ▸ Set.subset_union_left))
        (hu_int_B.mono_set (hunion ▸ Set.subset_union_right))]
    have hcs_set (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) (hS_sub : S ⊆ Metric.ball x R) :
        (∫ z in S, u z ∂volume) ^ 2 ≤ volume.real S * ∫ z in S, u z ^ 2 ∂volume := by
      have hS_fin : volume S < ∞ := (measure_mono hS_sub).trans_lt measure_ball_lt_top
      have hfin_S : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hS_fin.ne
      have h1_mem : MemLp (fun _ : EuclideanSpace ℝ (Fin (n + 1)) ↦ (1 : ℝ)) 2
          (volume.restrict S) := memLp_const (1 : ℝ)
      have hu_mem : MemLp u 2 (volume.restrict S) :=
        (memLp_two_iff_integrable_sq (hu_int_B.mono_set hS_sub).aestronglyMeasurable).mpr
          (hu_sq_int_B.mono_set hS_sub)
      have hcs := integral_mul_sq_le_mul h1_mem hu_mem
      simpa [setIntegral_const, smul_eq_mul] using hcs
    have hcs_G : (∫ z in Gx, u z ∂volume) ^ 2 ≤
        volume.real (Metric.ball x R) * ∫ z in Gx, u z ^ 2 ∂volume := by
      refine (hcs_set Gx (hunion ▸ Set.subset_union_left)).trans ?_
      have hle_vol : volume.real Gx ≤ volume.real (Metric.ball x R) :=
        measureReal_mono (hunion ▸ Set.subset_union_left) measure_ball_lt_top.ne
      exact mul_le_mul_of_nonneg_right hle_vol (setIntegral_nonneg hGx_meas fun _ _ ↦ sq_nonneg _)
    have hpor := volume_ball_inter_infDist_lt_le hn hF x ht_pos hη_pos hη8
    have hBx_vol : volume.real Bx ≤ C_por * η * volume.real (Metric.ball x R) := by
      have h1 : volume Bx ≤ ENNReal.ofReal (C_por * η * volume.real (Metric.ball x R)) := by
        rw [hV_eq, ENNReal.ofReal_mul (by positivity), ← hvol_ball x hR_pos]
        exact hpor
      rw [Measure.real]
      exact (ENNReal.toReal_le_of_le_ofReal (by positivity) h1)
    have hcs_B : (∫ z in Bx, u z ∂volume) ^ 2 ≤
        C_por * η * volume.real (Metric.ball x R) * ∫ z in Metric.ball x R, u z ^ 2 ∂volume := by
      refine (hcs_set Bx (hunion ▸ Set.subset_union_right)).trans ?_
      have hle_int : ∫ z in Bx, u z ^ 2 ∂volume ≤ ∫ z in Metric.ball x R, u z ^ 2 ∂volume :=
        setIntegral_mono_set hu_sq_int_B (ae_of_all _ fun _ ↦ sq_nonneg _)
          (ae_of_all _ fun _ hz ↦ (hunion ▸ Set.subset_union_right) hz)
      exact mul_le_mul hBx_vol hle_int (setIntegral_nonneg hBx_meas fun _ _ ↦ sq_nonneg _)
        (by positivity)
    have hsq_real : u x ^ 2 ≤
        (2 / volume.real (Metric.ball x R)) * (∫ z in Gx, u z ^ 2 ∂volume) +
        (2 * C_por * η / volume.real (Metric.ball x R)) *
          (∫ z in Metric.ball x R, u z ^ 2 ∂volume) := by
      have h2ab : (volume.real (Metric.ball x R) * u x) ^ 2 ≤
          2 * (∫ z in Gx, u z ∂volume) ^ 2 + 2 * (∫ z in Bx, u z ∂volume) ^ 2 := by
        rw [hsplit]
        nlinarith [sq_nonneg ((∫ z in Gx, u z ∂volume) - ∫ z in Bx, u z ∂volume)]
      have hmul : volume.real (Metric.ball x R) ^ 2 * u x ^ 2 ≤
          volume.real (Metric.ball x R) *
            (2 * (∫ z in Gx, u z ^ 2 ∂volume) +
              2 * C_por * η * (∫ z in Metric.ball x R, u z ^ 2 ∂volume)) := by
        calc volume.real (Metric.ball x R) ^ 2 * u x ^ 2
            = (volume.real (Metric.ball x R) * u x) ^ 2 := (mul_pow _ _ 2).symm
          _ ≤ 2 * (∫ z in Gx, u z ∂volume) ^ 2 + 2 * (∫ z in Bx, u z ∂volume) ^ 2 := h2ab
          _ ≤ 2 * (volume.real (Metric.ball x R) * ∫ z in Gx, u z ^ 2 ∂volume) +
                2 * (C_por * η * volume.real (Metric.ball x R) *
                  ∫ z in Metric.ball x R, u z ^ 2 ∂volume) := by gcongr
          _ = volume.real (Metric.ball x R) *
                (2 * (∫ z in Gx, u z ^ 2 ∂volume) +
                  2 * C_por * η * (∫ z in Metric.ball x R, u z ^ 2 ∂volume)) := by ring
      have hdiv := div_le_div_of_nonneg_right hmul (sq_nonneg (volume.real (Metric.ball x R)))
      calc u x ^ 2
          = volume.real (Metric.ball x R) ^ 2 * u x ^ 2 /
              volume.real (Metric.ball x R) ^ 2 := by field_simp
        _ ≤ volume.real (Metric.ball x R) *
              (2 * (∫ z in Gx, u z ^ 2 ∂volume) +
                2 * C_por * η * (∫ z in Metric.ball x R, u z ^ 2 ∂volume)) /
              volume.real (Metric.ball x R) ^ 2 := hdiv
        _ = (2 / volume.real (Metric.ball x R)) * (∫ z in Gx, u z ^ 2 ∂volume) +
              (2 * C_por * η / volume.real (Metric.ball x R)) *
                (∫ z in Metric.ball x R, u z ^ 2 ∂volume) := by field_simp
    have hGx_eq : ENNReal.ofReal (∫ z in Gx, u z ^ 2 ∂volume) =
        ∫⁻ z in Gx, ENNReal.ofReal (u z ^ 2) ∂volume :=
      ofReal_integral_eq_lintegral_ofReal (hu_sq_int_B.mono_set (hunion ▸ Set.subset_union_left))
        (ae_of_all _ fun _ ↦ sq_nonneg _)
    have hB_eq : ENNReal.ofReal (∫ z in Metric.ball x R, u z ^ 2 ∂volume) =
        ∫⁻ z in Metric.ball x R, ENNReal.ofReal (u z ^ 2) ∂volume :=
      ofReal_integral_eq_lintegral_ofReal hu_sq_int_B (ae_of_all _ fun _ ↦ sq_nonneg _)
    rw [← hV_eq]
    calc ENNReal.ofReal (u x ^ 2)
        ≤ ENNReal.ofReal
            ((2 / volume.real (Metric.ball x R)) * (∫ z in Gx, u z ^ 2 ∂volume) +
              (2 * C_por * η / volume.real (Metric.ball x R)) *
                (∫ z in Metric.ball x R, u z ^ 2 ∂volume)) := ENNReal.ofReal_le_ofReal hsq_real
      _ = ENNReal.ofReal (2 / volume.real (Metric.ball x R)) *
            ENNReal.ofReal (∫ z in Gx, u z ^ 2 ∂volume) +
          ENNReal.ofReal (2 * C_por * η / volume.real (Metric.ball x R)) *
            ENNReal.ofReal (∫ z in Metric.ball x R, u z ^ 2 ∂volume) := by
          rw [ENNReal.ofReal_add
              (mul_nonneg (by positivity) (setIntegral_nonneg hGx_meas fun _ _ ↦ sq_nonneg _))
              (mul_nonneg (by positivity)
                (setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _)),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
      _ = _ := by rw [hGx_eq, hB_eq]
  -- Step 2: Truncated weights ψ_δ(s) = min(1, s / δ)² and finiteness of I_δ.
  let ψ (δ s : ℝ) : ℝ := (min 1 (s / δ)) ^ 2
  have hψ_nn (δ s : ℝ) : 0 ≤ ψ δ s := sq_nonneg _
  have hψ_le_one (δ : ℝ) {s : ℝ} (hs : 0 ≤ s) (hδ : 0 < δ) : ψ δ s ≤ 1 := by
    dsimp only [ψ]
    have h1 : 0 ≤ min 1 (s / δ) := le_min zero_le_one (div_nonneg hs hδ.le)
    have h2 : min 1 (s / δ) ≤ 1 := min_le_left _ _
    nlinarith
  have hψ_scale {δ s₁ s₂ : ℝ} (hδ : 0 < δ) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
      (hle : s₁ ≤ (4 / 3 : ℝ) * s₂) : ψ δ s₁ ≤ (4 / 3 : ℝ) ^ 2 * ψ δ s₂ := by
    dsimp only [ψ]
    have hmin : min 1 (s₁ / δ) ≤ (4 / 3 : ℝ) * min 1 (s₂ / δ) := by
      rw [mul_min_of_nonneg _ _ (by norm_num)]
      refine le_min ((min_le_left _ _).trans (by norm_num)) ?_
      exact (min_le_right _ _).trans
        (by rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hle hδ.le)
    have h0 : 0 ≤ min 1 (s₁ / δ) := le_min zero_le_one (div_nonneg hs₁ hδ.le)
    calc (min 1 (s₁ / δ)) ^ 2
        ≤ ((4 / 3 : ℝ) * min 1 (s₂ / δ)) ^ 2 := pow_le_pow_left₀ h0 hmin 2
      _ = (4 / 3 : ℝ) ^ 2 * (min 1 (s₂ / δ)) ^ 2 := mul_pow _ _ 2
  have hI_fin (δ : ℝ) (hδ : 0 < δ) :
      ∫⁻ x in Eᶜ, ENNReal.ofReal (ψ δ (Metric.infDist x E) *
        Metric.infDist x E * u x ^ 2) ∂volume < ∞ := by
    have hC_pos : 0 < C := hE.pos_constant
    set B4 : Set (EuclideanSpace ℝ (Fin (n + 1))) := Metric.ball y₀ (4 * r₀)
    have hsplit_set : Eᶜ ⊆ (Eᶜ ∩ B4) ∪ B4ᶜ := fun x hx ↦ by
      by_cases h : x ∈ B4
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr h
    have hu_near_bd (x : EuclideanSpace ℝ (Fin (n + 1))) (hx : x ∈ Eᶜ) :
        |u x| ≤ ((n : ℝ) + 2) * (4 : ℝ) ^ (n + 1) *
          ((10 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * C / (1 - (2 : ℝ)⁻¹)) *
          (Metric.infDist x E)⁻¹ := by
      have ht_pos : 0 < Metric.infDist x E :=
        (hE.isClosed.notMem_iff_infDist_pos hE.nonempty).mp hx
      obtain ⟨x₀, hx₀E, hxx₀⟩ := (Metric.infDist_lt_iff hE.nonempty).mp
        (show Metric.infDist x E < 2 * Metric.infDist x E by linarith)
      have hint_dom := hE.integrable_add_norm_rpow_neg hn x₀ ht_pos zero_lt_one
      have hdom_val : ∫ y in E, (Metric.infDist x E + ‖x₀ - y‖) ^ (-((n : ℝ) + 1)) ∂μH[n] ≤
          ((10 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * C / (1 - (2 : ℝ)⁻¹)) *
            (Metric.infDist x E)⁻¹ := by
        have hlin := hE.lintegral_add_norm_rpow_neg_le hn x₀ ht_pos zero_lt_one
        rw [Real.rpow_neg_one, Real.rpow_neg_one] at hlin
        rw [← ofReal_integral_eq_lintegral_ofReal hint_dom
          (ae_of_all _ fun _ ↦ Real.rpow_nonneg (by positivity) _)] at hlin
        have h1sub : (0 : ℝ) < 1 - (2 : ℝ)⁻¹ := by norm_num
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlin
      have hker_dom : ∀ y ∈ E, |rieszDerivKernel n j k (x - y)| ≤
          ((n : ℝ) + 2) * (4 : ℝ) ^ (n + 1) *
            (Metric.infDist x E + ‖x₀ - y‖) ^ (-((n : ℝ) + 1)) := fun y hyE ↦ by
        have hne : x - y ≠ 0 := sub_ne_zero.mpr fun h ↦ hx (h ▸ hyE)
        have hxy_ge : Metric.infDist x E ≤ ‖x - y‖ := by
          rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hyE
        have htri : ‖x₀ - y‖ ≤ ‖x₀ - x‖ + ‖x - y‖ := by
          simpa [dist_eq_norm] using dist_triangle x₀ x y
        have hx₀x : ‖x₀ - x‖ < 2 * Metric.infDist x E := by
          rw [← dist_eq_norm, dist_comm]; exact hxx₀
        have hle4 : (1 / 4 : ℝ) * (Metric.infDist x E + ‖x₀ - y‖) ≤ ‖x - y‖ := by linarith
        have hpow : ‖x - y‖ ^ (-((n : ℝ) + 1)) ≤
            (4 : ℝ) ^ (n + 1) * (Metric.infDist x E + ‖x₀ - y‖) ^ (-((n : ℝ) + 1)) := by
          have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hle4
            (by linarith : -((n : ℝ) + 1) ≤ 0)
          rw [Real.mul_rpow (by positivity) (by positivity)] at h1
          have h4eq : ((1 / 4 : ℝ)) ^ (-((n : ℝ) + 1)) = (4 : ℝ) ^ (n + 1) := by
            rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
              ← Real.rpow_natCast (4 : ℝ) (n + 1)]
            push_cast; rfl
          rwa [h4eq] at h1
        calc |rieszDerivKernel n j k (x - y)|
            ≤ ((n : ℝ) + 2) * ‖x - y‖ ^ (-((n : ℝ) + 1)) := abs_rieszDerivKernel_le j k hne
          _ ≤ ((n : ℝ) + 2) * ((4 : ℝ) ^ (n + 1) *
                (Metric.infDist x E + ‖x₀ - y‖) ^ (-((n : ℝ) + 1))) := by gcongr
          _ = ((n : ℝ) + 2) * (4 : ℝ) ^ (n + 1) *
                (Metric.infDist x E + ‖x₀ - y‖) ^ (-((n : ℝ) + 1)) := by ring
      have hint_E := hE.integrableOn_rieszDerivKernel hn j k hx
      calc |u x|
          ≤ ∫ y in G, |rieszDerivKernel n j k (x - y)| ∂μH[n] := abs_integral_le_integral_abs
        _ ≤ ∫ y in E, |rieszDerivKernel n j k (x - y)| ∂μH[n] :=
            setIntegral_mono_set hint_E.abs (ae_of_all _ fun _ ↦ abs_nonneg _)
              (ae_of_all _ fun _ hy ↦ hGE hy)
        _ ≤ ∫ y in E, ((n : ℝ) + 2) * (4 : ℝ) ^ (n + 1) *
              (Metric.infDist x E + ‖x₀ - y‖) ^ (-((n : ℝ) + 1)) ∂μH[n] :=
            setIntegral_mono_on hint_E.abs (hint_dom.const_mul _)
              hE.isClosed.measurableSet hker_dom
        _ = ((n : ℝ) + 2) * (4 : ℝ) ^ (n + 1) *
              ∫ y in E, (Metric.infDist x E + ‖x₀ - y‖) ^ (-((n : ℝ) + 1)) ∂μH[n] :=
            integral_const_mul _ _
        _ ≤ ((n : ℝ) + 2) * (4 : ℝ) ^ (n + 1) *
              (((10 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * C / (1 - (2 : ℝ)⁻¹)) *
                (Metric.infDist x E)⁻¹) := by gcongr
        _ = _ := by ring
    set M_near : ℝ := ((n : ℝ) + 2) * (4 : ℝ) ^ (n + 1) *
      ((10 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * C / (1 - (2 : ℝ)⁻¹))
    have h1sub : (0 : ℝ) < 1 - (2 : ℝ)⁻¹ := by norm_num
    have hMnear_pos : 0 < M_near := by dsimp only [M_near]; positivity
    have hpart1 : ∫⁻ x in Eᶜ ∩ B4, ENNReal.ofReal (ψ δ (Metric.infDist x E) *
        Metric.infDist x E * u x ^ 2) ∂volume < ∞ := by
      have hpt1 : ∀ x ∈ Eᶜ ∩ B4,
          ENNReal.ofReal (ψ δ (Metric.infDist x E) * Metric.infDist x E * u x ^ 2) ≤
            ENNReal.ofReal (M_near ^ 2 * (4 * r₀) / δ ^ 2) := fun x ⟨hxEc, hxB4⟩ ↦ by
        have ht_pos : 0 < Metric.infDist x E :=
          (hE.isClosed.notMem_iff_infDist_pos hE.nonempty).mp hxEc
        have ht_lt : Metric.infDist x E < 4 * r₀ :=
          (Metric.infDist_le_dist_of_mem hy₀).trans_lt (Metric.mem_ball.mp hxB4)
        have hψ_le : ψ δ (Metric.infDist x E) ≤ (Metric.infDist x E / δ) ^ 2 :=
          pow_le_pow_left₀ (le_min zero_le_one (by positivity)) (min_le_right _ _) 2
        have hu_sq : u x ^ 2 ≤ M_near ^ 2 * (Metric.infDist x E)⁻¹ ^ 2 := by
          calc u x ^ 2 = |u x| ^ 2 := (sq_abs _).symm
            _ ≤ (M_near * (Metric.infDist x E)⁻¹) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (hu_near_bd x hxEc) 2
            _ = M_near ^ 2 * (Metric.infDist x E)⁻¹ ^ 2 := mul_pow _ _ 2
        refine ENNReal.ofReal_le_ofReal ?_
        calc ψ δ (Metric.infDist x E) * Metric.infDist x E * u x ^ 2
            ≤ (Metric.infDist x E / δ) ^ 2 * Metric.infDist x E *
                (M_near ^ 2 * (Metric.infDist x E)⁻¹ ^ 2) := by gcongr
          _ = M_near ^ 2 * Metric.infDist x E / δ ^ 2 := by field_simp
          _ ≤ M_near ^ 2 * (4 * r₀) / δ ^ 2 := by gcongr
      calc ∫⁻ x in Eᶜ ∩ B4, ENNReal.ofReal (ψ δ (Metric.infDist x E) *
            Metric.infDist x E * u x ^ 2) ∂volume
          ≤ ∫⁻ _ in Eᶜ ∩ B4, ENNReal.ofReal (M_near ^ 2 * (4 * r₀) / δ ^ 2) ∂volume :=
            setLIntegral_mono' (hE.isClosed.measurableSet.compl.inter measurableSet_ball) hpt1
        _ = ENNReal.ofReal (M_near ^ 2 * (4 * r₀) / δ ^ 2) * volume (Eᶜ ∩ B4) :=
            setLIntegral_const _ _
        _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            ((measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top)
    set M_far : ℝ := ((n : ℝ) + 2) * (4 / 3 : ℝ) ^ (n + 1) * μH[n].real G
    have hMfar_nn : 0 ≤ M_far := by dsimp only [M_far]; positivity
    have hpart2 : ∫⁻ x in B4ᶜ, ENNReal.ofReal (ψ δ (Metric.infDist x E) *
        Metric.infDist x E * u x ^ 2) ∂volume < ∞ := by
      have hpt2 : ∀ x ∈ B4ᶜ,
          ENNReal.ofReal (ψ δ (Metric.infDist x E) * Metric.infDist x E * u x ^ 2) ≤
            ENNReal.ofReal (M_far ^ 2) *
              ENNReal.ofReal (‖x - y₀‖ ^ (-((2 * n + 1 : ℕ) : ℝ))) := fun x hxB4c ↦ by
        have hx_ge : 4 * r₀ ≤ ‖x - y₀‖ := by
          simpa [B4, Metric.mem_ball, dist_eq_norm] using hxB4c
        have hx_pos : 0 < ‖x - y₀‖ := lt_of_lt_of_le (by positivity) hx_ge
        have hxy_ge : ∀ y ∈ G, (3 / 4 : ℝ) * ‖x - y₀‖ ≤ ‖x - y‖ := fun y hy ↦ by
          have hy_lt : ‖y - y₀‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hGB hy
          have htri : ‖x - y₀‖ ≤ ‖x - y‖ + ‖y - y₀‖ := by
            simpa [dist_eq_norm] using dist_triangle x y y₀
          linarith
        have hker_far : ∀ y ∈ G, |rieszDerivKernel n j k (x - y)| ≤
            ((n : ℝ) + 2) * (4 / 3 : ℝ) ^ (n + 1) * ‖x - y₀‖ ^ (-((n : ℝ) + 1)) := fun y hy ↦ by
          have hge := hxy_ge y hy
          have hne : x - y ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hge)
          have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hge
            (by linarith : -((n : ℝ) + 1) ≤ 0)
          rw [Real.mul_rpow (by positivity) hx_pos.le] at hpow
          have h34 : ((3 / 4 : ℝ)) ^ (-((n : ℝ) + 1)) = (4 / 3 : ℝ) ^ (n + 1) := by
            have hcast : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; rfl
            rw [hcast, Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow, inv_div]
          rw [h34] at hpow
          calc |rieszDerivKernel n j k (x - y)|
              ≤ ((n : ℝ) + 2) * ‖x - y‖ ^ (-((n : ℝ) + 1)) := abs_rieszDerivKernel_le j k hne
            _ ≤ ((n : ℝ) + 2) * ((4 / 3 : ℝ) ^ (n + 1) * ‖x - y₀‖ ^ (-((n : ℝ) + 1))) := by gcongr
            _ = _ := by ring
        have hu_far : |u x| ≤ M_far * ‖x - y₀‖ ^ (-((n : ℝ) + 1)) := by
          have hfin_G : IsFiniteMeasure (μH[n].restrict G) :=
            isFiniteMeasure_restrict.mpr hG_fin.ne
          have hcont_G : ContinuousOn (fun y ↦ rieszDerivKernel n j k (x - y)) G :=
            (continuousOn_rieszDerivKernel n j k).comp
              (continuous_const.sub continuous_id).continuousOn fun y hy ↦
                norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hxy_ge y hy))
          have hint_G : IntegrableOn (fun y ↦ rieszDerivKernel n j k (x - y)) G μH[n] :=
            Integrable.of_bound (hcont_G.aestronglyMeasurable hG_meas)
              (((n : ℝ) + 2) * (4 / 3 : ℝ) ^ (n + 1) * ‖x - y₀‖ ^ (-((n : ℝ) + 1)))
              ((ae_restrict_mem hG_meas).mono fun y hy ↦ by
                rw [Real.norm_eq_abs]; exact hker_far y hy)
          calc |u x|
              ≤ ∫ y in G, |rieszDerivKernel n j k (x - y)| ∂μH[n] := abs_integral_le_integral_abs
            _ ≤ ∫ _ in G, ((n : ℝ) + 2) * (4 / 3 : ℝ) ^ (n + 1) *
                  ‖x - y₀‖ ^ (-((n : ℝ) + 1)) ∂μH[n] :=
                setIntegral_mono_on hint_G.abs (integrableOn_const hG_fin.ne) hG_meas hker_far
            _ = M_far * ‖x - y₀‖ ^ (-((n : ℝ) + 1)) := by
                rw [setIntegral_const, smul_eq_mul]; dsimp only [M_far]; ring
        have hdist_le : Metric.infDist x E ≤ ‖x - y₀‖ := by
          rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hy₀
        have hψ1 : ψ δ (Metric.infDist x E) ≤ 1 := hψ_le_one δ Metric.infDist_nonneg hδ
        have hpow_comb : ‖x - y₀‖ * (‖x - y₀‖ ^ (-((n : ℝ) + 1))) ^ 2 =
            ‖x - y₀‖ ^ (-((2 * n + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast (‖x - y₀‖ ^ (-((n : ℝ) + 1))) 2,
            ← Real.rpow_mul hx_pos.le]
          conv_lhs => lhs; rw [← Real.rpow_one ‖x - y₀‖]
          rw [← Real.rpow_add hx_pos]; congr 1; push_cast; ring
        rw [← ENNReal.ofReal_mul (sq_nonneg M_far)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc ψ δ (Metric.infDist x E) * Metric.infDist x E * u x ^ 2
            ≤ 1 * ‖x - y₀‖ * (M_far * ‖x - y₀‖ ^ (-((n : ℝ) + 1))) ^ 2 := by
              have husq : u x ^ 2 ≤ (M_far * ‖x - y₀‖ ^ (-((n : ℝ) + 1))) ^ 2 := by
                rw [← sq_abs (u x)]; exact pow_le_pow_left₀ (abs_nonneg _) hu_far 2
              have h1 : ψ δ (Metric.infDist x E) * Metric.infDist x E ≤ 1 * ‖x - y₀‖ :=
                mul_le_mul hψ1 hdist_le Metric.infDist_nonneg zero_le_one
              exact mul_le_mul h1 husq (sq_nonneg _) (by positivity)
          _ = M_far ^ 2 * (‖x - y₀‖ * (‖x - y₀‖ ^ (-((n : ℝ) + 1))) ^ 2) := by ring
          _ = M_far ^ 2 * ‖x - y₀‖ ^ (-((2 * n + 1 : ℕ) : ℝ)) := by rw [hpow_comb]
      calc ∫⁻ x in B4ᶜ, ENNReal.ofReal (ψ δ (Metric.infDist x E) *
            Metric.infDist x E * u x ^ 2) ∂volume
          ≤ ∫⁻ x in B4ᶜ, ENNReal.ofReal (M_far ^ 2) *
              ENNReal.ofReal (‖x - y₀‖ ^ (-((2 * n + 1 : ℕ) : ℝ))) ∂volume :=
            setLIntegral_mono' measurableSet_ball.compl hpt2
        _ = ENNReal.ofReal (M_far ^ 2) *
              ∫⁻ x in B4ᶜ, ENNReal.ofReal (‖x - y₀‖ ^ (-((2 * n + 1 : ℕ) : ℝ))) ∂volume :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (lintegral_rpow_neg_compl_ball_lt_top n hn y₀ (by positivity))
    calc ∫⁻ x in Eᶜ, ENNReal.ofReal (ψ δ (Metric.infDist x E) *
          Metric.infDist x E * u x ^ 2) ∂volume
        ≤ ∫⁻ x in (Eᶜ ∩ B4) ∪ B4ᶜ, ENNReal.ofReal (ψ δ (Metric.infDist x E) *
            Metric.infDist x E * u x ^ 2) ∂volume := lintegral_mono_set hsplit_set
      _ ≤ (∫⁻ x in Eᶜ ∩ B4, ENNReal.ofReal (ψ δ (Metric.infDist x E) *
            Metric.infDist x E * u x ^ 2) ∂volume) +
          (∫⁻ x in B4ᶜ, ENNReal.ofReal (ψ δ (Metric.infDist x E) *
            Metric.infDist x E * u x ^ 2) ∂volume) := lintegral_union_le _ _ _
      _ < ∞ := ENNReal.add_lt_top.mpr ⟨hpart1, hpart2⟩
  -- Step 3: Self-absorption for each δ > 0 via Tonelli.
  have hI_le (δ : ℝ) (hδ : 0 < δ) :
      ∫⁻ x in Eᶜ, ENNReal.ofReal (ψ δ (Metric.infDist x E) *
        Metric.infDist x E * u x ^ 2) ∂volume ≤
      ENNReal.ofReal C_harm *
        ∫⁻ z in Fᶜ, ENNReal.ofReal (Metric.infDist z F * u z ^ 2) ∂volume := by
    set I_δ : ℝ≥0∞ := ∫⁻ x in Eᶜ, ENNReal.ofReal (ψ δ (Metric.infDist x E) *
      Metric.infDist x E * u x ^ 2) ∂volume
    set J_F : ℝ≥0∞ := ∫⁻ z in Fᶜ, ENNReal.ofReal (Metric.infDist z F * u z ^ 2) ∂volume
    have hEc_meas : MeasurableSet Eᶜ := hE.isClosed.measurableSet.compl
    have hFc_meas : MeasurableSet Fᶜ := hF.isClosed.measurableSet.compl
    have hu_sq_measE : AEMeasurable (fun z ↦ ENNReal.ofReal (u z ^ 2)) (volume.restrict Eᶜ) :=
      ((hu_contE.pow 2).aestronglyMeasurable hEc_meas).aemeasurable.ennreal_ofReal
    have hu_sq_measEF : AEMeasurable (fun z ↦ ENNReal.ofReal (u z ^ 2))
        (volume.restrict (Eᶜ ∩ Fᶜ)) :=
      (((hu_contE.mono Set.inter_subset_left).pow 2).aestronglyMeasurable
        (hEc_meas.inter hFc_meas)).aemeasurable.ennreal_ofReal
    -- Kernel for the good term: K₁(x, z) = 1_{z ∈ B(x, t/4), dist(z, F) ≥ η t} *
    --   ψ_δ(t) * t * (2 / ((t/4)^(n+1) * ω)) * u(z)² on Eᶜ × (Eᶜ ∩ Fᶜ).
    let P_good : Set (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :=
      {p | dist p.2 p.1 < Metric.infDist p.1 E / 4 ∧
        η * Metric.infDist p.1 E ≤ Metric.infDist p.2 F}
    have hPgood_meas : MeasurableSet P_good :=
      (isOpen_lt (continuous_snd.dist continuous_fst)
        (((Metric.continuous_infDist_pt E).comp continuous_fst).div_const 4)).measurableSet.inter
      (isClosed_le (continuous_const.mul ((Metric.continuous_infDist_pt E).comp continuous_fst))
        ((Metric.continuous_infDist_pt F).comp continuous_snd)).measurableSet
    let P_bad : Set (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :=
      {p | dist p.2 p.1 < Metric.infDist p.1 E / 4}
    have hPbad_meas : MeasurableSet P_bad :=
      (isOpen_lt (continuous_snd.dist continuous_fst)
        (((Metric.continuous_infDist_pt E).comp continuous_fst).div_const 4)).measurableSet
    let K_good (x z : EuclideanSpace ℝ (Fin (n + 1))) : ℝ≥0∞ :=
      P_good.indicator (fun p ↦ ENNReal.ofReal
        (ψ δ (Metric.infDist p.1 E) * Metric.infDist p.1 E *
          (2 / ((Metric.infDist p.1 E / 4) ^ (n + 1) * ω))) *
        ENNReal.ofReal (u p.2 ^ 2)) (x, z)
    let K_bad (x z : EuclideanSpace ℝ (Fin (n + 1))) : ℝ≥0∞ :=
      P_bad.indicator (fun p ↦ ENNReal.ofReal
        (ψ δ (Metric.infDist p.1 E) * Metric.infDist p.1 E *
          (2 * C_por * η / ((Metric.infDist p.1 E / 4) ^ (n + 1) * ω))) *
        ENNReal.ofReal (u p.2 ^ 2)) (x, z)
    have hKgood_meas : AEMeasurable (Function.uncurry K_good)
        ((volume.restrict Eᶜ).prod (volume.restrict (Eᶜ ∩ Fᶜ))) := by
      have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin (n + 1)) ×
            EuclideanSpace ℝ (Fin (n + 1)) ↦ ENNReal.ofReal
              (ψ δ (Metric.infDist p.1 E) * Metric.infDist p.1 E *
                (2 / ((Metric.infDist p.1 E / 4) ^ (n + 1) * ω)))) := by
        have hd1 : Measurable (fun p : EuclideanSpace ℝ (Fin (n + 1)) ×
            EuclideanSpace ℝ (Fin (n + 1)) ↦ Metric.infDist p.1 E) :=
          ((Metric.continuous_infDist_pt E).comp continuous_fst).measurable
        exact (((measurable_const.min (hd1.div_const δ)).pow_const 2).mul hd1 |>.mul
          (measurable_const.div (((hd1.div_const 4).pow_const (n + 1)).mul
            measurable_const))).ennreal_ofReal
      exact (h1.aemeasurable.mul hu_sq_measEF.comp_snd).indicator hPgood_meas
    have hKbad_meas : AEMeasurable (Function.uncurry K_bad)
        ((volume.restrict Eᶜ).prod (volume.restrict Eᶜ)) := by
      have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin (n + 1)) ×
            EuclideanSpace ℝ (Fin (n + 1)) ↦ ENNReal.ofReal
              (ψ δ (Metric.infDist p.1 E) * Metric.infDist p.1 E *
                (2 * C_por * η / ((Metric.infDist p.1 E / 4) ^ (n + 1) * ω)))) := by
        have hd1 : Measurable (fun p : EuclideanSpace ℝ (Fin (n + 1)) ×
            EuclideanSpace ℝ (Fin (n + 1)) ↦ Metric.infDist p.1 E) :=
          ((Metric.continuous_infDist_pt E).comp continuous_fst).measurable
        exact (((measurable_const.min (hd1.div_const δ)).pow_const 2).mul hd1 |>.mul
          (measurable_const.div (((hd1.div_const 4).pow_const (n + 1)).mul
            measurable_const))).ennreal_ofReal
      exact (h1.aemeasurable.mul hu_sq_measE.comp_snd).indicator hPbad_meas
    have hpt_x : ∀ x ∈ Eᶜ,
        ENNReal.ofReal (ψ δ (Metric.infDist x E) * Metric.infDist x E * u x ^ 2) ≤
          (∫⁻ z in Eᶜ ∩ Fᶜ, K_good x z ∂volume) + ∫⁻ z in Eᶜ, K_bad x z ∂volume := fun x hx ↦ by
      have ht_pos : 0 < Metric.infDist x E :=
        (hE.isClosed.notMem_iff_infDist_pos hE.nonempty).mp hx
      have hB_sub_Ec : Metric.ball x (Metric.infDist x E / 4) ⊆ Eᶜ := fun z hz hze ↦ by
        have h1 : Metric.infDist x E ≤ dist x z := Metric.infDist_le_dist_of_mem hze
        have h2 : dist x z < Metric.infDist x E / 4 := by
          rw [dist_comm]; exact Metric.mem_ball.mp hz
        linarith
      have hGx_sub : {z ∈ Metric.ball x (Metric.infDist x E / 4) |
          η * Metric.infDist x E ≤ Metric.infDist z F} ⊆ Eᶜ ∩ Fᶜ := fun z ⟨hzB, hzF⟩ ↦ by
        refine ⟨hB_sub_Ec hzB, fun hzF_in ↦ ?_⟩
        rw [Metric.infDist_zero_of_mem hzF_in] at hzF
        linarith [mul_pos hη_pos ht_pos]
      have hGx_meas : MeasurableSet {z ∈ Metric.ball x (Metric.infDist x E / 4) |
          η * Metric.infDist x E ≤ Metric.infDist z F} :=
        measurableSet_ball.inter
          (isClosed_le continuous_const (Metric.continuous_infDist_pt F)).measurableSet
      have hG_eq : ENNReal.ofReal (ψ δ (Metric.infDist x E) * Metric.infDist x E *
            (2 / ((Metric.infDist x E / 4) ^ (n + 1) * ω))) *
            (∫⁻ z in {z ∈ Metric.ball x (Metric.infDist x E / 4) |
                η * Metric.infDist x E ≤ Metric.infDist z F},
              ENNReal.ofReal (u z ^ 2) ∂volume) =
          ∫⁻ z in Eᶜ ∩ Fᶜ, K_good x z ∂volume := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        have h1 : ∫⁻ z in Eᶜ ∩ Fᶜ, K_good x z ∂volume =
            ∫⁻ z in Eᶜ ∩ Fᶜ, {z ∈ Metric.ball x (Metric.infDist x E / 4) |
              η * Metric.infDist x E ≤ Metric.infDist z F}.indicator
              (fun z ↦ ENNReal.ofReal (ψ δ (Metric.infDist x E) * Metric.infDist x E *
                (2 / ((Metric.infDist x E / 4) ^ (n + 1) * ω))) *
                ENNReal.ofReal (u z ^ 2)) z ∂volume := by
          refine setLIntegral_congr_fun (hEc_meas.inter hFc_meas) fun z _ ↦ ?_
          by_cases hz : dist z x < Metric.infDist x E / 4 ∧
              η * Metric.infDist x E ≤ Metric.infDist z F
          · simp [K_good, P_good, hz, Metric.mem_ball]
          · simp [K_good, P_good, hz, Metric.mem_ball]
        rw [h1, lintegral_indicator hGx_meas, Measure.restrict_restrict hGx_meas,
          Set.inter_eq_self_of_subset_left hGx_sub]
      have hB_eq : ENNReal.ofReal (ψ δ (Metric.infDist x E) * Metric.infDist x E *
            (2 * C_por * η / ((Metric.infDist x E / 4) ^ (n + 1) * ω))) *
            (∫⁻ z in Metric.ball x (Metric.infDist x E / 4), ENNReal.ofReal (u z ^ 2) ∂volume) =
          ∫⁻ z in Eᶜ, K_bad x z ∂volume := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        have h1 : ∫⁻ z in Eᶜ, K_bad x z ∂volume =
            ∫⁻ z in Eᶜ, (Metric.ball x (Metric.infDist x E / 4)).indicator
              (fun z ↦ ENNReal.ofReal (ψ δ (Metric.infDist x E) * Metric.infDist x E *
                (2 * C_por * η / ((Metric.infDist x E / 4) ^ (n + 1) * ω))) *
                ENNReal.ofReal (u z ^ 2)) z ∂volume := by
          refine setLIntegral_congr_fun hEc_meas fun z _ ↦ ?_
          by_cases hz : dist z x < Metric.infDist x E / 4
          · simp [K_bad, P_bad, hz, Metric.mem_ball]
          · simp [K_bad, P_bad, hz, Metric.mem_ball]
        rw [h1, lintegral_indicator measurableSet_ball,
          Measure.restrict_restrict measurableSet_ball,
          Set.inter_eq_self_of_subset_left hB_sub_Ec]
      rw [ENNReal.ofReal_mul (mul_nonneg (hψ_nn _ _) ht_pos.le)]
      refine (mul_le_mul_right (hu_sq_le x hx) _).trans_eq ?_
      rw [mul_add, ← mul_assoc, ← mul_assoc,
        ← ENNReal.ofReal_mul (mul_nonneg (hψ_nn _ _) ht_pos.le),
        ← ENNReal.ofReal_mul (mul_nonneg (hψ_nn _ _) ht_pos.le), hG_eq, hB_eq]
    -- Bound the good double integral by C_good * J_F.
    have hgood_bound :
        ∫⁻ x in Eᶜ, (∫⁻ z in Eᶜ ∩ Fᶜ, K_good x z ∂volume) ∂volume ≤
          ENNReal.ofReal C_good * J_F := by
      rw [lintegral_lintegral_swap hKgood_meas]
      have hinner (z : EuclideanSpace ℝ (Fin (n + 1))) (hz : z ∈ Eᶜ ∩ Fᶜ) :
          ∫⁻ x in Eᶜ, K_good x z ∂volume ≤
            ENNReal.ofReal C_good * ENNReal.ofReal (Metric.infDist z F * u z ^ 2) := by
        have htz_E : 0 < Metric.infDist z E :=
          (hE.isClosed.notMem_iff_infDist_pos hE.nonempty).mp hz.1
        have htz_F : 0 < Metric.infDist z F :=
          (hF.isClosed.notMem_iff_infDist_pos hF.nonempty).mp hz.2
        have hpt_z (x : EuclideanSpace ℝ (Fin (n + 1))) :
            K_good x z ≤ (Metric.ball z (Metric.infDist z E / 3)).indicator
              (fun _ ↦ ENNReal.ofReal (2 * η⁻¹ * Metric.infDist z F /
                ((Metric.infDist z E / 5) ^ (n + 1) * ω)) * ENNReal.ofReal (u z ^ 2)) x := by
          by_cases hp : (x, z) ∈ P_good
          · have hzx : dist z x < Metric.infDist x E / 4 := hp.1
            have htx_lo : (4 / 5 : ℝ) * Metric.infDist z E ≤ Metric.infDist x E := by
              have h1 : Metric.infDist z E ≤ Metric.infDist x E + dist z x :=
                Metric.infDist_le_infDist_add_dist
              linarith
            have htx_hi : Metric.infDist x E ≤ (4 / 3 : ℝ) * Metric.infDist z E := by
              have h1 : Metric.infDist x E ≤ Metric.infDist z E + dist x z :=
                Metric.infDist_le_infDist_add_dist
              rw [dist_comm] at h1; linarith
            have hxB : x ∈ Metric.ball z (Metric.infDist z E / 3) := by
              rw [Metric.mem_ball, dist_comm]; linarith
            rw [Set.indicator_of_mem hxB]
            dsimp only [K_good]; rw [Set.indicator_of_mem hp]
            refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
            have htx_pos : 0 < Metric.infDist x E := lt_of_lt_of_le (by positivity) htx_lo
            have hψ1 : ψ δ (Metric.infDist x E) ≤ 1 := hψ_le_one δ htx_pos.le hδ
            have htx_F : Metric.infDist x E ≤ η⁻¹ * Metric.infDist z F := by
              have h1 : η * Metric.infDist x E ≤ Metric.infDist z F := hp.2
              calc Metric.infDist x E = η⁻¹ * (η * Metric.infDist x E) := by field_simp
                _ ≤ η⁻¹ * Metric.infDist z F := by gcongr
            have hden : Metric.infDist z E / 5 ≤ Metric.infDist x E / 4 := by linarith
            calc ψ δ (Metric.infDist x E) * Metric.infDist x E *
                  (2 / ((Metric.infDist x E / 4) ^ (n + 1) * ω))
                = ψ δ (Metric.infDist x E) * (2 * Metric.infDist x E) /
                    ((Metric.infDist x E / 4) ^ (n + 1) * ω) := by ring
              _ ≤ 1 * (2 * (η⁻¹ * Metric.infDist z F)) /
                    ((Metric.infDist z E / 5) ^ (n + 1) * ω) := by gcongr
              _ = 2 * η⁻¹ * Metric.infDist z F /
                    ((Metric.infDist z E / 5) ^ (n + 1) * ω) := by ring
          · dsimp only [K_good]; rw [Set.indicator_of_notMem hp]; exact bot_le
        calc ∫⁻ x in Eᶜ, K_good x z ∂volume
            ≤ ∫⁻ x in Eᶜ, (Metric.ball z (Metric.infDist z E / 3)).indicator
                (fun _ ↦ ENNReal.ofReal (2 * η⁻¹ * Metric.infDist z F /
                  ((Metric.infDist z E / 5) ^ (n + 1) * ω)) *
                  ENNReal.ofReal (u z ^ 2)) x ∂volume := lintegral_mono hpt_z
          _ ≤ ∫⁻ x, (Metric.ball z (Metric.infDist z E / 3)).indicator
                (fun _ ↦ ENNReal.ofReal (2 * η⁻¹ * Metric.infDist z F /
                  ((Metric.infDist z E / 5) ^ (n + 1) * ω)) *
                  ENNReal.ofReal (u z ^ 2)) x ∂volume := setLIntegral_le_lintegral _ _
          _ = ENNReal.ofReal (2 * η⁻¹ * Metric.infDist z F /
                ((Metric.infDist z E / 5) ^ (n + 1) * ω)) * ENNReal.ofReal (u z ^ 2) *
                volume (Metric.ball z (Metric.infDist z E / 3)) := by
              rw [lintegral_indicator measurableSet_ball, setLIntegral_const]
          _ = ENNReal.ofReal C_good * ENNReal.ofReal (Metric.infDist z F * u z ^ 2) := by
              rw [hvol_ball z (by positivity), mul_comm _ (ENNReal.ofReal (u z ^ 2)), mul_assoc,
                ← ENNReal.ofReal_mul (by positivity), mul_comm (ENNReal.ofReal (u z ^ 2)),
                ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul hCgood_pos.le]
              congr 1; dsimp only [C_good]
              have hrat : (Metric.infDist z E / 3) ^ (n + 1) /
                  (Metric.infDist z E / 5) ^ (n + 1) = (5 / 3 : ℝ) ^ (n + 1) := by
                rw [← div_pow]; congr 1; field_simp
              calc 2 * η⁻¹ * Metric.infDist z F / ((Metric.infDist z E / 5) ^ (n + 1) * ω) *
                    ((Metric.infDist z E / 3) ^ (n + 1) * ω) * u z ^ 2
                  = 2 * η⁻¹ * ((Metric.infDist z E / 3) ^ (n + 1) /
                      (Metric.infDist z E / 5) ^ (n + 1)) * (Metric.infDist z F * u z ^ 2) := by
                    field_simp
                _ = 2 * η⁻¹ * (5 / 3 : ℝ) ^ (n + 1) * (Metric.infDist z F * u z ^ 2) := by
                    rw [hrat]
      calc ∫⁻ z in Eᶜ ∩ Fᶜ, (∫⁻ x in Eᶜ, K_good x z ∂volume) ∂volume
          ≤ ∫⁻ z in Eᶜ ∩ Fᶜ,
              ENNReal.ofReal C_good * ENNReal.ofReal (Metric.infDist z F * u z ^ 2) ∂volume :=
            setLIntegral_mono' (hEc_meas.inter hFc_meas) hinner
        _ = ENNReal.ofReal C_good *
              ∫⁻ z in Eᶜ ∩ Fᶜ, ENNReal.ofReal (Metric.infDist z F * u z ^ 2) ∂volume :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal C_good * J_F :=
            mul_le_mul_right (lintegral_mono_set Set.inter_subset_right) _
    -- Bound the bad double integral by (1/2) * I_δ.
    have hbad_bound :
        ∫⁻ x in Eᶜ, (∫⁻ z in Eᶜ, K_bad x z ∂volume) ∂volume ≤ ENNReal.ofReal (1 / 2) * I_δ := by
      rw [lintegral_lintegral_swap hKbad_meas]
      have hinner (z : EuclideanSpace ℝ (Fin (n + 1))) (hz : z ∈ Eᶜ) :
          ∫⁻ x in Eᶜ, K_bad x z ∂volume ≤
            ENNReal.ofReal (1 / 2) *
              ENNReal.ofReal (ψ δ (Metric.infDist z E) * Metric.infDist z E * u z ^ 2) := by
        have htz_E : 0 < Metric.infDist z E :=
          (hE.isClosed.notMem_iff_infDist_pos hE.nonempty).mp hz
        have hpt_z (x : EuclideanSpace ℝ (Fin (n + 1))) :
            K_bad x z ≤ (Metric.ball z (Metric.infDist z E / 3)).indicator
              (fun _ ↦ ENNReal.ofReal ((4 / 3 : ℝ) ^ 3 * ψ δ (Metric.infDist z E) *
                Metric.infDist z E * (2 * C_por * η /
                  ((Metric.infDist z E / 5) ^ (n + 1) * ω))) * ENNReal.ofReal (u z ^ 2)) x := by
          by_cases hp : (x, z) ∈ P_bad
          · have hzx : dist z x < Metric.infDist x E / 4 := hp
            have htx_lo : (4 / 5 : ℝ) * Metric.infDist z E ≤ Metric.infDist x E := by
              have h1 : Metric.infDist z E ≤ Metric.infDist x E + dist z x :=
                Metric.infDist_le_infDist_add_dist
              linarith
            have htx_hi : Metric.infDist x E ≤ (4 / 3 : ℝ) * Metric.infDist z E := by
              have h1 : Metric.infDist x E ≤ Metric.infDist z E + dist x z :=
                Metric.infDist_le_infDist_add_dist
              rw [dist_comm] at h1; linarith
            have hxB : x ∈ Metric.ball z (Metric.infDist z E / 3) := by
              rw [Metric.mem_ball, dist_comm]; linarith
            rw [Set.indicator_of_mem hxB]
            dsimp only [K_bad]; rw [Set.indicator_of_mem hp]
            refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
            have htx_pos : 0 < Metric.infDist x E := lt_of_lt_of_le (by positivity) htx_lo
            have hψ_sc : ψ δ (Metric.infDist x E) ≤
                (4 / 3 : ℝ) ^ 2 * ψ δ (Metric.infDist z E) :=
              hψ_scale hδ htx_pos.le htz_E.le htx_hi
            have hden : Metric.infDist z E / 5 ≤ Metric.infDist x E / 4 := by linarith
            calc ψ δ (Metric.infDist x E) * Metric.infDist x E *
                  (2 * C_por * η / ((Metric.infDist x E / 4) ^ (n + 1) * ω))
                ≤ ((4 / 3 : ℝ) ^ 2 * ψ δ (Metric.infDist z E)) *
                    ((4 / 3 : ℝ) * Metric.infDist z E) *
                    (2 * C_por * η / ((Metric.infDist z E / 5) ^ (n + 1) * ω)) := by gcongr
              _ = (4 / 3 : ℝ) ^ 3 * ψ δ (Metric.infDist z E) * Metric.infDist z E *
                    (2 * C_por * η / ((Metric.infDist z E / 5) ^ (n + 1) * ω)) := by ring
          · dsimp only [K_bad]; rw [Set.indicator_of_notMem hp]; exact bot_le
        calc ∫⁻ x in Eᶜ, K_bad x z ∂volume
            ≤ ∫⁻ x in Eᶜ, (Metric.ball z (Metric.infDist z E / 3)).indicator
                (fun _ ↦ ENNReal.ofReal ((4 / 3 : ℝ) ^ 3 * ψ δ (Metric.infDist z E) *
                  Metric.infDist z E * (2 * C_por * η /
                    ((Metric.infDist z E / 5) ^ (n + 1) * ω))) *
                  ENNReal.ofReal (u z ^ 2)) x ∂volume := lintegral_mono hpt_z
          _ ≤ ∫⁻ x, (Metric.ball z (Metric.infDist z E / 3)).indicator
                (fun _ ↦ ENNReal.ofReal ((4 / 3 : ℝ) ^ 3 * ψ δ (Metric.infDist z E) *
                  Metric.infDist z E * (2 * C_por * η /
                    ((Metric.infDist z E / 5) ^ (n + 1) * ω))) *
                  ENNReal.ofReal (u z ^ 2)) x ∂volume := setLIntegral_le_lintegral _ _
          _ = ENNReal.ofReal ((4 / 3 : ℝ) ^ 3 * ψ δ (Metric.infDist z E) * Metric.infDist z E *
                (2 * C_por * η / ((Metric.infDist z E / 5) ^ (n + 1) * ω))) *
                ENNReal.ofReal (u z ^ 2) * volume (Metric.ball z (Metric.infDist z E / 3)) := by
              rw [lintegral_indicator measurableSet_ball, setLIntegral_const]
          _ ≤ ENNReal.ofReal (1 / 2) *
                ENNReal.ofReal (ψ δ (Metric.infDist z E) * Metric.infDist z E * u z ^ 2) := by
              rw [hvol_ball z (by positivity), mul_comm _ (ENNReal.ofReal (u z ^ 2)), mul_assoc,
                ← ENNReal.ofReal_mul (by positivity), mul_comm (ENNReal.ofReal (u z ^ 2)),
                ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
              refine ENNReal.ofReal_le_ofReal ?_
              have hrat : (Metric.infDist z E / 3) ^ (n + 1) /
                  (Metric.infDist z E / 5) ^ (n + 1) = (5 / 3 : ℝ) ^ (n + 1) := by
                rw [← div_pow]; congr 1; field_simp
              have hmain : (4 / 3 : ℝ) ^ 3 * ψ δ (Metric.infDist z E) * Metric.infDist z E *
                    (2 * C_por * η / ((Metric.infDist z E / 5) ^ (n + 1) * ω)) *
                    ((Metric.infDist z E / 3) ^ (n + 1) * ω) * u z ^ 2 =
                  (2 * C_por * η * K_geo) *
                    (ψ δ (Metric.infDist z E) * Metric.infDist z E * u z ^ 2) := by
                dsimp only [K_geo]
                calc (4 / 3 : ℝ) ^ 3 * ψ δ (Metric.infDist z E) * Metric.infDist z E *
                      (2 * C_por * η / ((Metric.infDist z E / 5) ^ (n + 1) * ω)) *
                      ((Metric.infDist z E / 3) ^ (n + 1) * ω) * u z ^ 2
                    = 2 * C_por * η * ((4 / 3 : ℝ) ^ 3 * ((Metric.infDist z E / 3) ^ (n + 1) /
                        (Metric.infDist z E / 5) ^ (n + 1))) *
                        (ψ δ (Metric.infDist z E) * Metric.infDist z E * u z ^ 2) := by field_simp
                  _ = 2 * C_por * η * ((4 / 3 : ℝ) ^ 3 * (5 / 3 : ℝ) ^ (n + 1)) *
                        (ψ δ (Metric.infDist z E) * Metric.infDist z E * u z ^ 2) := by rw [hrat]
              rw [hmain]
              exact mul_le_mul_of_nonneg_right hη_abs
                (mul_nonneg (mul_nonneg (hψ_nn _ _) htz_E.le) (sq_nonneg _))
      calc ∫⁻ z in Eᶜ, (∫⁻ x in Eᶜ, K_bad x z ∂volume) ∂volume
          ≤ ∫⁻ z in Eᶜ, ENNReal.ofReal (1 / 2) *
              ENNReal.ofReal (ψ δ (Metric.infDist z E) * Metric.infDist z E * u z ^ 2) ∂volume :=
            setLIntegral_mono' hEc_meas hinner
        _ = ENNReal.ofReal (1 / 2) * I_δ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    have hboot : I_δ ≤ ENNReal.ofReal C_good * J_F + ENNReal.ofReal (1 / 2) * I_δ := by
      have hmeas_good : AEMeasurable (fun x ↦ ∫⁻ z in Eᶜ ∩ Fᶜ, K_good x z ∂volume)
          (volume.restrict Eᶜ) := hKgood_meas.lintegral_prod_right'
      calc I_δ
          ≤ ∫⁻ x in Eᶜ, ((∫⁻ z in Eᶜ ∩ Fᶜ, K_good x z ∂volume) +
              ∫⁻ z in Eᶜ, K_bad x z ∂volume) ∂volume := setLIntegral_mono' hEc_meas hpt_x
        _ = (∫⁻ x in Eᶜ, (∫⁻ z in Eᶜ ∩ Fᶜ, K_good x z ∂volume) ∂volume) +
              ∫⁻ x in Eᶜ, (∫⁻ z in Eᶜ, K_bad x z ∂volume) ∂volume :=
            lintegral_add_left' hmeas_good _
        _ ≤ ENNReal.ofReal C_good * J_F + ENNReal.ofReal (1 / 2) * I_δ :=
            add_le_add hgood_bound hbad_bound
    by_cases hJ_top : J_F = ⊤
    · rw [hJ_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']; exact le_top
    · have hI_ne : I_δ ≠ ⊤ := (hI_fin δ hδ).ne
      have hreal : I_δ.toReal ≤ C_good * J_F.toReal + (1 / 2 : ℝ) * I_δ.toReal := by
        have hsum_ne : ENNReal.ofReal C_good * J_F + ENNReal.ofReal (1 / 2) * I_δ ≠ ⊤ :=
          ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJ_top,
            ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI_ne⟩
        have h1 := ENNReal.toReal_mono hsum_ne hboot
        rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJ_top)
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI_ne),
          ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal hCgood_pos.le, ENNReal.toReal_ofReal (by norm_num)] at h1
        exact h1
      have hreal2 : I_δ.toReal ≤ C_harm * J_F.toReal := by dsimp only [C_harm]; linarith
      calc I_δ = ENNReal.ofReal I_δ.toReal := (ENNReal.ofReal_toReal hI_ne).symm
        _ ≤ ENNReal.ofReal (C_harm * J_F.toReal) := ENNReal.ofReal_le_ofReal hreal2
        _ = ENNReal.ofReal C_harm * ENNReal.ofReal J_F.toReal := ENNReal.ofReal_mul (by positivity)
        _ = ENNReal.ofReal C_harm * J_F := by rw [ENNReal.ofReal_toReal hJ_top]
  -- Step 4: Monotone convergence δ_m = 1 / (m + 1) ↓ 0.
  let fseq (m : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ≥0∞ :=
    ENNReal.ofReal (ψ (1 / ((m : ℝ) + 1)) (Metric.infDist x E) *
      Metric.infDist x E * u x ^ 2)
  have hf_meas (m : ℕ) : AEMeasurable (fseq m) (volume.restrict Eᶜ) := by
    have hcont_m : ContinuousOn (fun x ↦ ψ (1 / ((m : ℝ) + 1)) (Metric.infDist x E) *
        Metric.infDist x E * u x ^ 2) Eᶜ := by
      have hψc : Continuous (fun x ↦ ψ (1 / ((m : ℝ) + 1)) (Metric.infDist x E)) :=
        (continuous_const.min ((Metric.continuous_infDist_pt E).div_const _)).pow 2
      exact (hψc.continuousOn.mul (Metric.continuous_infDist_pt E).continuousOn).mul
        (hu_contE.pow 2)
    exact (hcont_m.aestronglyMeasurable hE.isClosed.measurableSet.compl).aemeasurable.ennreal_ofReal
  have hf_mono : ∀ x, Monotone (fun m ↦ fseq m x) := fun x m₁ m₂ hle ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    have hden : (1 / ((m₂ : ℝ) + 1)) ≤ 1 / ((m₁ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hle 1)
    have hdiv : Metric.infDist x E / (1 / ((m₁ : ℝ) + 1)) ≤
        Metric.infDist x E / (1 / ((m₂ : ℝ) + 1)) :=
      div_le_div_of_nonneg_left Metric.infDist_nonneg (by positivity) hden
    have hψ_le : ψ (1 / ((m₁ : ℝ) + 1)) (Metric.infDist x E) ≤
        ψ (1 / ((m₂ : ℝ) + 1)) (Metric.infDist x E) := by
      dsimp only [ψ]
      exact pow_le_pow_left₀
        (le_min zero_le_one (div_nonneg Metric.infDist_nonneg (by positivity)))
        (min_le_min_left 1 hdiv) 2
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hψ_le Metric.infDist_nonneg) (sq_nonneg _)
  have hsup_eq : ∀ x ∈ Eᶜ,
      (⨆ m : ℕ, fseq m x) =
        ENNReal.ofReal ((rieszTheta n j k E b x) ^ 2 / Metric.infDist x E) := fun x hx ↦ by
    rw [htheta_sq_E x hx]
    have ht_pos : 0 < Metric.infDist x E :=
      (hE.isClosed.notMem_iff_infDist_pos hE.nonempty).mp hx
    refine le_antisymm ?_ ?_
    · refine iSup_le fun m ↦ ENNReal.ofReal_le_ofReal ?_
      have hψ1 : ψ (1 / ((m : ℝ) + 1)) (Metric.infDist x E) ≤ 1 :=
        hψ_le_one _ ht_pos.le (by positivity)
      calc ψ (1 / ((m : ℝ) + 1)) (Metric.infDist x E) * Metric.infDist x E * u x ^ 2
          ≤ 1 * Metric.infDist x E * u x ^ 2 := by gcongr
        _ = Metric.infDist x E * u x ^ 2 := by ring
    · obtain ⟨m, hm⟩ := exists_nat_gt (Metric.infDist x E)⁻¹
      have hge1 : 1 ≤ Metric.infDist x E / (1 / ((m : ℝ) + 1)) := by
        rw [div_eq_mul_inv, one_div, inv_inv]
        have hm1 : (Metric.infDist x E)⁻¹ ≤ (m : ℝ) + 1 := by linarith
        calc (1 : ℝ) = Metric.infDist x E * (Metric.infDist x E)⁻¹ :=
              (mul_inv_cancel₀ ht_pos.ne').symm
          _ ≤ Metric.infDist x E * ((m : ℝ) + 1) := by gcongr
      have hψeq : ψ (1 / ((m : ℝ) + 1)) (Metric.infDist x E) = 1 := by
        dsimp only [ψ]; rw [min_eq_left hge1, one_pow]
      refine le_iSup_of_le m ?_
      dsimp only [fseq]; rw [hψeq, one_mul]
  have hF_congr : ∫⁻ z in Fᶜ, ENNReal.ofReal (Metric.infDist z F * u z ^ 2) ∂volume =
      ∫⁻ z in Fᶜ, ENNReal.ofReal ((rieszTheta n j k F b z) ^ 2 / Metric.infDist z F) ∂volume :=
    setLIntegral_congr_fun hF.isClosed.measurableSet.compl fun z hz ↦ by rw [htheta_sq_F z hz]
  calc ∫⁻ x in Eᶜ, ENNReal.ofReal ((rieszTheta n j k E b x) ^ 2 / Metric.infDist x E) ∂volume
      = ∫⁻ x in Eᶜ, (⨆ m : ℕ, fseq m x) ∂volume :=
        setLIntegral_congr_fun hE.isClosed.measurableSet.compl fun x hx ↦ (hsup_eq x hx).symm
    _ = ⨆ m : ℕ, ∫⁻ x in Eᶜ, fseq m x ∂volume :=
        lintegral_iSup' hf_meas (ae_of_all _ hf_mono)
    _ ≤ ENNReal.ofReal C_harm *
          ∫⁻ z in Fᶜ, ENNReal.ofReal (Metric.infDist z F * u z ^ 2) ∂volume :=
        iSup_le fun m ↦ hI_le (1 / ((m : ℝ) + 1)) (by positivity)
    _ = ENNReal.ofReal C_harm *
          ∫⁻ z in Fᶜ, ENNReal.ofReal ((rieszTheta n j k F b z) ^ 2 / Metric.infDist z F)
            ∂volume := by rw [hF_congr]

/-- **Test-Function Tent-Average Bound $(\bigstar\bigstar)$**: Combining harmonic absorption with
Theorem 1A (`MeasureTheory.exists_lintegral_rieszCancelOp_sq_le`), whenever $F$ is $(n, C_F)$-ADR
and satisfies the coordinate `rieszTheta` $L^2$ square-function bound with constant
$C_{\mathrm{SF}}$, every bounded measurable $G \subseteq E \cap F \cap B(y_0, r_0)$ satisfies
$$\int_{\mathrm{nearSet}\,E} \bigl(A_x^E(\mathbf{1}_G)\bigr)^2
    \frac{(\Theta_{j,k}^E(1)(x))^2}{\mathrm{dist}(x, E)}\,dx
  \le M_1(n, C, C_F, C_{\mathrm{SF}}) \, \mathcal{H}^n(G).$$ -/
theorem exists_lintegral_tentAvg_indicator_sq_mul_le (n : ℕ) (hn : 1 ≤ n)
    {C : ℝ} (C_F : ℝ) {C_SF : ℝ} (hC : 0 < C) (hCSF : 0 < C_SF) :
    ∃ M₁ : ℝ, 0 < M₁ ∧
      ∀ ⦃E F : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄,
        IsADRegularSetWith n C E → IsADRegularSetWith n C_F F →
        (∀ (j k : Fin (n + 1)) ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
          MemLp f 2 (μH[n].restrict F) →
          ∫⁻ z in Fᶜ, ENNReal.ofReal ((rieszTheta n j k F f z) ^ 2 / Metric.infDist z F) ∂volume ≤
            ENNReal.ofReal C_SF * ∫⁻ y in F, ENNReal.ofReal (f y ^ 2) ∂μH[n]) →
        ∀ (j k : Fin (n + 1)) {y₀ : EuclideanSpace ℝ (Fin (n + 1))}, y₀ ∈ E →
          ∀ {r₀ : ℝ}, 0 < r₀ →
            ∀ {G : Set (EuclideanSpace ℝ (Fin (n + 1)))},
              MeasurableSet G → G ⊆ E → G ⊆ F → G ⊆ Metric.ball y₀ r₀ →
              ∫⁻ x in nearSet E,
                  ENNReal.ofReal
                    ((rTentAvg n E (G.indicator (fun _ ↦ (1 : ℝ))) x) ^ 2 *
                      ((rieszThetaOne n j k E x) ^ 2 / Metric.infDist x E)) ∂volume ≤
                ENNReal.ofReal M₁ * μH[n] G := by
  obtain ⟨C_harm, hCharm_pos, hHarm⟩ := exists_lintegral_rieszTheta_indicator_le n hn C_F
  obtain ⟨C_can, hCcan_pos, hCan⟩ := exists_lintegral_rieszCancelOp_sq_le hn hC
  set M₁ : ℝ := 2 * (C_harm * C_SF + C_can)
  refine ⟨M₁, by positivity,
    fun E F hE hF hSF j k {y₀} hy₀ {r₀} hr₀ {G} hG_meas hGE hGF hGB ↦ ?_⟩
  let b : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := G.indicator (fun _ ↦ (1 : ℝ))
  have hG_fin : μH[n] G < ∞ :=
    (measure_mono (Set.subset_inter hGE hGB)).trans_lt
      ((hE.upper_bound_all hn y₀ hr₀).trans_lt ENNReal.ofReal_lt_top)
  have hb_memE : MemLp b 2 (μH[n].restrict E) := by
    refine (memLp_two_iff_integrable_sq
      (measurable_const.indicator hG_meas).aestronglyMeasurable).mpr ?_
    have hsq : (fun y ↦ b y ^ 2) = b := by ext y; by_cases hy : y ∈ G <;> simp [b, hy]
    rw [hsq]
    refine (integrable_indicator_iff hG_meas).mpr ?_
    rw [IntegrableOn, Measure.restrict_restrict hG_meas, Set.inter_eq_self_of_subset_left hGE]
    exact integrableOn_const hG_fin.ne
  have hb_memF : MemLp b 2 (μH[n].restrict F) := by
    refine (memLp_two_iff_integrable_sq
      (measurable_const.indicator hG_meas).aestronglyMeasurable).mpr ?_
    have hsq : (fun y ↦ b y ^ 2) = b := by ext y; by_cases hy : y ∈ G <;> simp [b, hy]
    rw [hsq]
    refine (integrable_indicator_iff hG_meas).mpr ?_
    rw [IntegrableOn, Measure.restrict_restrict hG_meas, Set.inter_eq_self_of_subset_left hGF]
    exact integrableOn_const hG_fin.ne
  have hb_l2_E : ∫⁻ y in E, ENNReal.ofReal (b y ^ 2) ∂μH[n] = μH[n] G := by
    have hfun : (fun y ↦ ENNReal.ofReal (b y ^ 2)) = G.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext y; by_cases hy : y ∈ G <;> simp [b, hy]
    rw [hfun, lintegral_indicator hG_meas, setLIntegral_one,
      Measure.restrict_apply hG_meas, Set.inter_eq_self_of_subset_left hGE]
  have hb_l2_F : ∫⁻ y in F, ENNReal.ofReal (b y ^ 2) ∂μH[n] = μH[n] G := by
    have hfun : (fun y ↦ ENNReal.ofReal (b y ^ 2)) = G.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext y; by_cases hy : y ∈ G <;> simp [b, hy]
    rw [hfun, lintegral_indicator hG_meas, setLIntegral_one,
      Measure.restrict_apply hG_meas, Set.inter_eq_self_of_subset_left hGF]
  have hpt : ∀ x ∈ nearSet E,
      ENNReal.ofReal ((rTentAvg n E b x) ^ 2 * ((rieszThetaOne n j k E x) ^ 2 /
          Metric.infDist x E)) ≤
        ENNReal.ofReal 2 * ENNReal.ofReal ((rieszTheta n j k E b x) ^ 2 / Metric.infDist x E) +
        ENNReal.ofReal 2 * ENNReal.ofReal ((rieszCancelOp n j k E b x) ^ 2 / Metric.infDist x E) :=
    fun x hx ↦ by
      have ht_pos : 0 < Metric.infDist x E :=
        (hE.isClosed.notMem_iff_infDist_pos hE.nonempty).mp hx.1
      have hid : rieszThetaOne n j k E x * rTentAvg n E b x =
          rieszTheta n j k E b x - rieszCancelOp n j k E b x := by
        rw [rieszCancelOp_def]; ring
      have hsq : (rTentAvg n E b x) ^ 2 * (rieszThetaOne n j k E x) ^ 2 ≤
          2 * (rieszTheta n j k E b x) ^ 2 + 2 * (rieszCancelOp n j k E b x) ^ 2 := by
        have h1 : (rieszThetaOne n j k E x * rTentAvg n E b x) ^ 2 =
            (rTentAvg n E b x) ^ 2 * (rieszThetaOne n j k E x) ^ 2 := by ring
        rw [← h1, hid]
        nlinarith [sq_nonneg (rieszTheta n j k E b x + rieszCancelOp n j k E b x)]
      have hdiv : (rTentAvg n E b x) ^ 2 * ((rieszThetaOne n j k E x) ^ 2 / Metric.infDist x E) ≤
          2 * ((rieszTheta n j k E b x) ^ 2 / Metric.infDist x E) +
          2 * ((rieszCancelOp n j k E b x) ^ 2 / Metric.infDist x E) := by
        calc (rTentAvg n E b x) ^ 2 * ((rieszThetaOne n j k E x) ^ 2 / Metric.infDist x E)
            = ((rTentAvg n E b x) ^ 2 * (rieszThetaOne n j k E x) ^ 2) /
                Metric.infDist x E := by ring
          _ ≤ (2 * (rieszTheta n j k E b x) ^ 2 + 2 * (rieszCancelOp n j k E b x) ^ 2) /
                Metric.infDist x E := div_le_div_of_nonneg_right hsq ht_pos.le
          _ = 2 * ((rieszTheta n j k E b x) ^ 2 / Metric.infDist x E) +
              2 * ((rieszCancelOp n j k E b x) ^ 2 / Metric.infDist x E) := by ring
      rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal hdiv
  have hnear_sub : nearSet E ⊆ Eᶜ := fun _ hx ↦ hx.1
  have hmeas_th : AEMeasurable
      (fun x ↦ ENNReal.ofReal 2 *
        ENNReal.ofReal ((rieszTheta n j k E b x) ^ 2 / Metric.infDist x E))
      (volume.restrict (nearSet E)) := by
    have hcont : ContinuousOn (fun x ↦ (rieszTheta n j k E b x) ^ 2 / Metric.infDist x E)
        (nearSet E) :=
      (((hE.continuousOn_rieszTheta hn j k hb_memE).mono hnear_sub).pow 2).div
        (Metric.continuous_infDist_pt E).continuousOn fun x hx ↦
          ((hE.isClosed.notMem_iff_infDist_pos hE.nonempty).mp hx.1).ne'
    exact aemeasurable_const.mul
      (hcont.aestronglyMeasurable (measurableSet_nearSet hE.isClosed)).aemeasurable.ennreal_ofReal
  calc ∫⁻ x in nearSet E,
        ENNReal.ofReal ((rTentAvg n E b x) ^ 2 *
          ((rieszThetaOne n j k E x) ^ 2 / Metric.infDist x E)) ∂volume
      ≤ ∫⁻ x in nearSet E,
          (ENNReal.ofReal 2 * ENNReal.ofReal ((rieszTheta n j k E b x) ^ 2 / Metric.infDist x E) +
           ENNReal.ofReal 2 * ENNReal.ofReal ((rieszCancelOp n j k E b x) ^ 2 /
             Metric.infDist x E)) ∂volume :=
        setLIntegral_mono' (measurableSet_nearSet hE.isClosed) hpt
    _ = (∫⁻ x in nearSet E, ENNReal.ofReal 2 *
          ENNReal.ofReal ((rieszTheta n j k E b x) ^ 2 / Metric.infDist x E) ∂volume) +
        (∫⁻ x in nearSet E, ENNReal.ofReal 2 *
          ENNReal.ofReal ((rieszCancelOp n j k E b x) ^ 2 / Metric.infDist x E) ∂volume) :=
        lintegral_add_left' hmeas_th _
    _ ≤ ENNReal.ofReal 2 *
          (∫⁻ x in Eᶜ, ENNReal.ofReal ((rieszTheta n j k E b x) ^ 2 / Metric.infDist x E) ∂volume) +
        ENNReal.ofReal 2 *
          (∫⁻ x in nearSet E, ENNReal.ofReal ((rieszCancelOp n j k E b x) ^ 2 /
            Metric.infDist x E) ∂volume) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact add_le_add (mul_le_mul_right (lintegral_mono_set hnear_sub) _) le_rfl
    _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal C_harm * (ENNReal.ofReal C_SF * μH[n] G)) +
        ENNReal.ofReal 2 * (ENNReal.ofReal C_can * μH[n] G) := by
        refine add_le_add ?_ ?_
        · refine mul_le_mul_right ?_ _
          refine (hHarm hE hF j k hy₀ hr₀ hG_meas hGE hGF hGB).trans ?_
          exact mul_le_mul_right ((hSF j k hb_memF).trans_eq (by rw [hb_l2_F])) _
        · exact mul_le_mul_right ((hCan hE j k hb_memE).trans_eq (by rw [hb_l2_E])) _
    _ = ENNReal.ofReal M₁ * μH[n] G := by
        rw [← mul_assoc (ENNReal.ofReal C_harm), ← ENNReal.ofReal_mul hCharm_pos.le,
          ← mul_assoc (ENNReal.ofReal 2), ← mul_assoc (ENNReal.ofReal 2),
          ← add_mul, ← mul_add, ← ENNReal.ofReal_add (by positivity) hCcan_pos.le,
          ← ENNReal.ofReal_mul zero_le_two]

end HarmonicAbsorptionMain

end MeasureTheory
