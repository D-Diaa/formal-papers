module

public import PaperLib.Analysis.HarmonicAnalysis.HomogeneousHardy.CalderonZygmundSum
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Calderón–Zygmund Decomposition and Distributional Limits on $\mathbb{H}^n$

This module assembles the full Calderón–Zygmund decomposition $f = g_\lambda + b_\lambda$ at
height $\lambda > 0$ for tempered distributions $f \in H^p(\mathbb{H}^n)$ ($0 < p \le 1$) and
proves all estimates and distributional limits needed for the Folland–Stein atomic decomposition
(Folland–Stein 1982, Theorem 3.30, pp. 104–114):

1. `PaperLib.CRHeisenberg.czGoodDist`: the good distribution $g_\lambda = f - b_\lambda$.
2. `PaperLib.CRHeisenberg.exists_radialMaximalFn_czGoodDist_le`: pointwise radial maximal estimates
   $M_\Phi g_\lambda(x) \le C\,\lambda\,H(x)$ on $\Omega_\lambda$ and
   $M_\Phi g_\lambda(x) \le C\,M_N f(x) + C\,\lambda\,H(x)$ on $\Omega_\lambda^c$.
3. `PaperLib.CRHeisenberg.exists_lintegral_sq_radialMaximalFn_czGoodDist_le`:
   $\int M_\Phi g_\lambda^2\,dV \le C\,\lambda^{2-p}\,\|f\|_{H^p}^p$.
4. `PaperLib.CRHeisenberg.exists_czGoodFun` and `PaperLib.CRHeisenberg.czGoodFun_ae_eq_on_compl`:
   $L^2$-representative $g_0$ of $g_\lambda$ with $g_0 = \sum_i P_i \eta_i$ a.e. on
   $\Omega_\lambda$, $|g_0| \le C\,\lambda$ a.e. on $\Omega_\lambda^c$, and
   $g_0^{(2)} = g_0^{(1)}$ a.e. on $\Omega_{\lambda_1}^c$ for $0 < \lambda_1 \le \lambda_2$.
5. `PaperLib.CRHeisenberg.tendsto_czGoodDist_atBot` and
   `PaperLib.CRHeisenberg.tendsto_czBadSum_atTop`: distributional limits
   $g_{2^k}(\varphi) \to 0$ as $k \to -\infty$ and $b_{2^k}(\varphi) \to 0$ as $k \to +\infty$.

## References

* G. B. Folland and E. M. Stein, *Hardy Spaces on Homogeneous Groups*, Mathematical Notes,
  Vol. 28, Princeton University Press, Princeton, NJ, 1982, Chapter 3, Theorem 3.30, pp. 104–114.
  ISBN: 978-0-691-08295-0; DOI: `10.1515/9780691222455`.

## Tags

Heisenberg group, Hardy space, Calderon-Zygmund decomposition, good distribution,
radial maximal function, distributional limit
-/

public noncomputable section

open Complex CRHeisenberg Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise SchwartzMap

namespace PaperLib.CRHeisenberg

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin (2 * n + 1))

private lemma euclidCoords_inv {n : ℕ} (u : CRHeisenberg n) :
    euclidCoords n u⁻¹ = -euclidCoords n u := by
  ext i; simp only [euclidCoords_apply, PiLp.neg_apply]
  generalize h : (coordIdxEquiv n).symm i = idx
  have hi := (Equiv.symm_apply_eq _).mp h; subst hi
  rcases idx with (j | j) | ⟨⟩
  · simp [coords_re]
  · simp [coords_im]
  · rw [coords_vert, coords_vert]; rfl

/-! ### 1. Definition of the Good Distribution -/

section GoodDef

/-- The Calderón–Zygmund good distribution $g = f - b \in \mathcal{S}'(\mathbb{H}^n)$ at height
$\lambda > 0$. -/
def czGoodDist (n s N : ℕ) {f : TemperedDist n} {lam : ℝ} (hlam : 0 < lam)
    (W : WhitneyCover n (grandLevelSet n N f lam))
    (hΩ : HomogeneousGroup.haarMeasure (CRHeisenberg n) (grandLevelSet n N f lam) < ⊤) :
    TemperedDist n :=
  f - czBadSum n s N hlam W hΩ

theorem czGoodDist_apply (n s N : ℕ) {f : TemperedDist n} {lam : ℝ} (hlam : 0 < lam)
    (W : WhitneyCover n (grandLevelSet n N f lam))
    (hΩ : HomogeneousGroup.haarMeasure (CRHeisenberg n) (grandLevelSet n N f lam) < ⊤)
    (φ : SchwartzSpace n) :
    czGoodDist n s N hlam W hΩ φ = f φ - czBadSum n s N hlam W hΩ φ := by
  unfold czGoodDist; rw [sub_apply]

theorem czGoodDist_add_czBadSum (n s N : ℕ) {f : TemperedDist n} {lam : ℝ} (hlam : 0 < lam)
    (W : WhitneyCover n (grandLevelSet n N f lam))
    (hΩ : HomogeneousGroup.haarMeasure (CRHeisenberg n) (grandLevelSet n N f lam) < ⊤) :
    czGoodDist n s N hlam W hΩ + czBadSum n s N hlam W hΩ = f := by
  unfold czGoodDist; exact sub_add_cancel f _

end GoodDef

/-! ### 2. Local Finite-Overlap Cancellation and Large-Scale `f` Estimate on $\Omega_\lambda$ -/

section LocalHelpers

private lemma ball_subset_of_six_radius {n : ℕ} {Ω : Set (CRHeisenberg n)}
    (W : WhitneyCover n Ω) (i₀ : W.idx) {x : CRHeisenberg n}
    (hx₀ : x ∈ Metric.ball (W.center i₀) (W.radius i₀)) {t : ℝ}
    (ht_le : t ≤ 6 * W.radius i₀) :
    Metric.ball x t ⊆ Ω := by
  intro y hy
  have hr₀ : 0 < W.radius i₀ := W.radius_pos i₀
  have hdist : dist y (W.center i₀) < 7 * W.radius i₀ := by
    have h1 : dist y x < t := Metric.mem_ball.mp hy
    have h2 : dist x (W.center i₀) < W.radius i₀ := Metric.mem_ball.mp hx₀
    have htri := dist_triangle y x (W.center i₀)
    linarith
  by_contra hy_not
  have hinf : Metric.infDist (W.center i₀) Ωᶜ ≤ dist (W.center i₀) y :=
    Metric.infDist_le_dist_of_mem hy_not
  rw [dist_comm] at hinf
  have hrad := W.radius_eq i₀
  linarith

private lemma finite_ball_intersect_whitney {n : ℕ} {Ω : Set (CRHeisenberg n)}
    (W : WhitneyCover n Ω) (i₀ : W.idx) {x : CRHeisenberg n}
    (hx₀ : x ∈ Metric.ball (W.center i₀) (W.radius i₀)) {t : ℝ}
    (ht_le : t ≤ 6 * W.radius i₀) :
    {i : W.idx |
      (Metric.ball x t ∩ Metric.ball (W.center i) (2 * W.radius i)).Nonempty}.Finite := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let r₀ := W.radius i₀
  have hr₀ : 0 < r₀ := W.radius_pos i₀
  let S := {i : W.idx | (Metric.ball x t ∩ Metric.ball (W.center i) (2 * W.radius i)).Nonempty}
  obtain ⟨x_star, hx_star_not, hx_star_dist⟩ := W.exists_compl_near i₀
  have hrad_bounds :
      ∀ i ∈ S, (3 / 13 : ℝ) * r₀ < W.radius i ∧ W.radius i < (9 / 4 : ℝ) * r₀ := by
    intro i hi
    rcases hi with ⟨y, hy1, hy2⟩
    have hyx : dist y x < t := Metric.mem_ball.mp hy1
    have hx_i0 : dist x (W.center i₀) < r₀ := Metric.mem_ball.mp hx₀
    have hy_i0 : dist y (W.center i₀) < 7 * r₀ := by
      have htri := dist_triangle y x (W.center i₀); linarith
    have hy_i : dist y (W.center i) < 2 * W.radius i := Metric.mem_ball.mp hy2
    constructor
    · obtain ⟨x_star', hx_star'_not, hx_star'_dist⟩ := W.exists_compl_near i
      have hinf0 : Metric.infDist (W.center i₀) Ωᶜ ≤ dist (W.center i₀) x_star' :=
        Metric.infDist_le_dist_of_mem hx_star'_not
      have htri1 := dist_triangle (W.center i₀) y x_star'
      have htri2 := dist_triangle y (W.center i) x_star'
      rw [dist_comm (W.center i₀) y] at htri1
      have hreq0 := W.radius_eq i₀
      linarith
    · have hinfi : Metric.infDist (W.center i) Ωᶜ ≤ dist (W.center i) x_star :=
        Metric.infDist_le_dist_of_mem hx_star_not
      have htri1 := dist_triangle (W.center i) y x_star
      have htri2 := dist_triangle y (W.center i₀) x_star
      rw [dist_comm (W.center i) y] at htri1
      have hreqi := W.radius_eq i
      linarith
  have hcore_sub : ∀ i ∈ S, Metric.ball (W.center i) (W.radius i / 4) ⊆
      Metric.ball (W.center i₀) (13 * r₀) := by
    intro i hi z hz
    have hhi := (hrad_bounds i hi).2
    rcases hi with ⟨y, hy1, hy2⟩
    have hz_i : dist z (W.center i) < W.radius i / 4 := Metric.mem_ball.mp hz
    have hy_i : dist y (W.center i) < 2 * W.radius i := Metric.mem_ball.mp hy2
    have hy_i0 : dist y (W.center i₀) < 7 * r₀ := by
      have h1 : dist y x < t := Metric.mem_ball.mp hy1
      have h2 : dist x (W.center i₀) < r₀ := Metric.mem_ball.mp hx₀
      have htri := dist_triangle y x (W.center i₀); linarith
    have htri1 := dist_triangle z (W.center i) y
    have htri2 := dist_triangle z y (W.center i₀)
    rw [dist_comm (W.center i) y] at htri1
    exact Metric.mem_ball.mpr (by linarith)
  have h1pos : 0 < μ (Metric.ball (1 : CRHeisenberg n) 1) :=
    Metric.isOpen_ball.measure_pos _ ⟨1, Metric.mem_ball_self zero_lt_one⟩
  have h1top : μ (Metric.ball (1 : CRHeisenberg n) 1) < ⊤ :=
    (measure_mono Metric.ball_subset_closedBall).trans_lt
      (haarMeasure_closedBall_one_pos_and_ne_top n).2.lt_top
  let c : ℝ≥0∞ := ENNReal.ofReal (((3 / 52 : ℝ) * r₀) ^ homogDim n) *
    μ (Metric.ball (1 : CRHeisenberg n) 1)
  have hc_pos : 0 < c := ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' h1pos.ne'
  have hc_top : c < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1top
  have hbig_top : μ (Metric.ball (W.center i₀) (13 * r₀)) < ⊤ := by
    rw [haarMeasure_ball (W.center i₀) (by positivity)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1top
  have hcore_ge :
      ∀ i ∈ S, c ≤ μ (Metric.ball (W.center i) (W.radius i / 4)) := fun i hi ↦ by
    have hlo := (hrad_bounds i hi).1
    rw [haarMeasure_ball (W.center i) (by linarith [W.radius_pos i])]
    dsimp [c, μ]
    gcongr
    linarith
  by_contra hinf
  have hS_inf : S.Infinite := hinf
  let M : ℕ := Nat.floor ((μ (Metric.ball (W.center i₀) (13 * r₀)) / c).toReal) + 1
  obtain ⟨F, hFS, hFcard⟩ := hS_inf.exists_subset_card_eq M
  have hdisj : (F : Set W.idx).PairwiseDisjoint
      (fun i ↦ Metric.ball (W.center i) (W.radius i / 4)) :=
    fun i _ j _ hij ↦ W.disjoint_cores hij
  have hsum_le : ∑ i ∈ F, μ (Metric.ball (W.center i) (W.radius i / 4)) ≤
      μ (Metric.ball (W.center i₀) (13 * r₀)) := by
    rw [← measure_biUnion_finset hdisj (fun _ _ ↦ Metric.isOpen_ball.measurableSet)]
    exact measure_mono (Set.iUnion₂_subset fun i hi ↦ hcore_sub i (hFS hi))
  have hMc_le : (M : ℝ≥0∞) * c ≤ μ (Metric.ball (W.center i₀) (13 * r₀)) := by
    calc (M : ℝ≥0∞) * c = ∑ _i ∈ F, c := by rw [Finset.sum_const, nsmul_eq_mul, hFcard]
      _ ≤ ∑ i ∈ F, μ (Metric.ball (W.center i) (W.radius i / 4)) :=
          Finset.sum_le_sum fun i hi ↦ hcore_ge i (hFS hi)
      _ ≤ μ (Metric.ball (W.center i₀) (13 * r₀)) := hsum_le
  have hM_le : (M : ℝ≥0∞) ≤ μ (Metric.ball (W.center i₀) (13 * r₀)) / c := by
    rwa [ENNReal.le_div_iff_mul_le (Or.inl hc_pos.ne') (Or.inl hc_top.ne)]
  have hdiv_ne_top : μ (Metric.ball (W.center i₀) (13 * r₀)) / c ≠ ⊤ :=
    ENNReal.div_ne_top hbig_top.ne hc_pos.ne'
  have hM_real : (M : ℝ) ≤ (μ (Metric.ball (W.center i₀) (13 * r₀)) / c).toReal := by
    have := ENNReal.toReal_mono hdiv_ne_top hM_le
    simpa using this
  have hfloor := Nat.lt_floor_add_one (μ (Metric.ball (W.center i₀) (13 * r₀)) / c).toReal
  have hM_cast : (M : ℝ) =
      (Nat.floor ((μ (Metric.ball (W.center i₀) (13 * r₀)) / c).toReal) : ℝ) + 1 := by
    dsimp [M]; push_cast; rfl
  linarith

private lemma czGoodDist_convKernel_eq_sum_of_le (n s N : ℕ) {f : TemperedDist n} {lam : ℝ}
    (hlam : 0 < lam) (W : WhitneyCover n (grandLevelSet n N f lam))
    (hΩ : HomogeneousGroup.haarMeasure (CRHeisenberg n) (grandLevelSet n N f lam) < ⊤)
    (i₀ : W.idx) {x : CRHeisenberg n} (hx₀ : x ∈ Metric.ball (W.center i₀) (W.radius i₀))
    {t : ℝ} (ht : 0 < t) (ht_le : t ≤ 6 * W.radius i₀) :
    let F := (finite_ball_intersect_whitney W i₀ hx₀ ht_le).toFinset
    let ψ := schwartzConvKernel (koranyiMollifier n) ht x
    czGoodDist n s N hlam W hΩ ψ =
      ∫ y : CRHeisenberg n,
        (∑ i ∈ F, czPoly n s W f i y * (W.pou i y : ℂ)) * schwartzEval ψ y
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) := by
  intro F ψ
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  have hψ_zero_outside : ∀ y : CRHeisenberg n, y ∉ Metric.ball x t →
      schwartzEval ψ y = 0 := by
    intro y hy
    rw [schwartzEval_schwartzConvKernel]
    have hge1 : 1 ≤ koranyiNorm (dilation t⁻¹ (y⁻¹ * x)) := by
      rw [koranyiNorm_dilation, abs_of_pos (inv_pos.mpr ht)]
      have hge : t ≤ dist y x := by simpa [Metric.mem_ball, not_lt] using hy
      have hkn : t ≤ koranyiNorm (y⁻¹ * x) := by rwa [dist_def] at hge
      calc (1 : ℝ) = t⁻¹ * t := (inv_mul_cancel₀ ht.ne').symm
        _ ≤ t⁻¹ * koranyiNorm (y⁻¹ * x) :=
            mul_le_mul_of_nonneg_left hkn (inv_nonneg.mpr ht.le)
    rw [koranyiMollifier_eq_zero_of_one_le n hge1, mul_zero]
  have hnotF : ∀ i : W.idx, i ∉ F →
      ∀ y ∈ Metric.ball (W.center i) (2 * W.radius i), schwartzEval ψ y = 0 := by
    intro i hi y hy
    apply hψ_zero_outside y
    intro hyt
    apply hi
    rw [Set.Finite.mem_toFinset]
    exact ⟨y, hyt, hy⟩
  have hψ_sum : ψ = ∑ i ∈ F, schwartzMulPouCLM W i ψ := by
    apply schwartzEval_injective; funext y
    have hsum_eval : schwartzEval (∑ i ∈ F, schwartzMulPouCLM W i ψ) y =
        ∑ i ∈ F, schwartzEval (schwartzMulPouCLM W i ψ) y := by
      induction F using Finset.cons_induction with
      | empty => simp [schwartzEval_zero]
      | cons a s ha ih =>
        rw [Finset.sum_cons, schwartzEval_add, Finset.sum_cons, ih]
    rw [hsum_eval]
    simp_rw [schwartzEval_schwartzMulPouCLM, ← Finset.mul_sum]
    by_cases hyt : y ∈ Metric.ball x t
    · have hyΩ : y ∈ grandLevelSet n N f lam := ball_subset_of_six_radius W i₀ hx₀ ht_le hyt
      have hpou_sum : ∑ i ∈ F, W.pou i y = 1 := by
        have hts : ∑' i : W.idx, W.pou i y = ∑ i ∈ F, W.pou i y := by
          refine tsum_eq_sum fun i hi ↦ ?_
          apply W.pou_eq_zero_of_notMem i
          intro hyi; apply hi
          rw [Set.Finite.mem_toFinset]; exact ⟨y, hyt, hyi⟩
        rw [← hts, W.tsum_pou_eq_one hyΩ]
      have hpou_sumC : ∑ i ∈ F, (W.pou i y : ℂ) = 1 := by
        rw [← Complex.ofReal_sum, hpou_sum, Complex.ofReal_one]
      rw [hpou_sumC, mul_one]
    · rw [hψ_zero_outside y hyt, zero_mul]
  have hbad_sum : czBadSum n s N hlam W hΩ ψ = ∑ i ∈ F, czBadPiece n s W f i ψ := by
    rw [czBadSum_apply, tsum_eq_sum (s := F)]
    intro i hi
    exact czBadPiece_eq_zero_of_eq_zero_on_ball n s W f i ψ (hnotF i hi)
  have hf_sum : f ψ = ∑ i ∈ F, f (schwartzMulPouCLM W i ψ) := by
    conv_lhs => rw [hψ_sum]
    exact map_sum f (fun i ↦ schwartzMulPouCLM W i ψ) F
  have hint_each : ∀ i ∈ F, Integrable
      (fun y ↦ czPoly n s W f i y * schwartzEval ψ y * (W.pou i y : ℂ)) μ := fun i _ ↦
    integrable_mul_pou W i
      ((continuous_of_mem_homogPolySubmodule (czPoly_mem n s W f i)).mul
        (continuous_schwartzEval ψ))
  rw [czGoodDist_apply, hbad_sum, hf_sum]
  simp_rw [czBadPiece_apply]
  rw [Finset.sum_sub_distrib, sub_sub_cancel]
  have hsum_int :
      ∑ i ∈ F, ∫ y : CRHeisenberg n,
          czPoly n s W f i y * schwartzEval ψ y * (W.pou i y : ℂ) ∂μ =
        ∫ y : CRHeisenberg n,
          ∑ i ∈ F, czPoly n s W f i y * schwartzEval ψ y * (W.pou i y : ℂ) ∂μ :=
    (integral_finsetSum F hint_each).symm
  rw [hsum_int]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma norm_distConv_f_le_of_six_radius_lt (n N : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {f : TemperedDist n} {lam : ℝ}, 0 < lam →
        ∀ (W : WhitneyCover n (grandLevelSet n N f lam)) (i₀ : W.idx) (x : CRHeisenberg n),
          x ∈ Metric.ball (W.center i₀) (W.radius i₀) →
            ∀ {t : ℝ} (ht : 0 < t), 6 * W.radius i₀ < t →
              ‖distConv f (koranyiMollifier n) ht x‖ₑ ≤ ENNReal.ofReal (C * lam) := by
  obtain ⟨Crec, hCrec, hrec⟩ := exists_heisenbergSchwartzNorm_recenter_bound n N
  let Φ := koranyiMollifier n
  let MΦ : ℝ := heisenbergSchwartzNorm n N Φ + 1
  have hMΦ_pos : 0 < MΦ := by dsimp [MΦ]; linarith [heisenbergSchwartzNorm_nonneg n N Φ]
  refine ⟨Crec * MΦ, by positivity, fun {f} {lam} hlam W i₀ x hx₀ {t} ht hgt ↦ ?_⟩
  let r₀ := W.radius i₀
  have hr₀ : 0 < r₀ := W.radius_pos i₀
  let ψ := schwartzConvKernel Φ ht x
  rw [distConv_def]
  obtain ⟨x_star, hx_star_not, hx_star_dist⟩ := W.exists_compl_near i₀
  have hM_le : grandMaximalFn n N f x_star ≤ ENNReal.ofReal lam :=
    not_lt.mp (mem_grandLevelSet_iff.not.mp hx_star_not)
  have hdist_x : dist x x_star < 11 * t := by
    have h1 : dist x (W.center i₀) < r₀ := Metric.mem_ball.mp hx₀
    have htri := dist_triangle x (W.center i₀) x_star
    linarith
  have hsupp : ∀ y : CRHeisenberg n, 2 * t ≤ dist y x →
      schwartzEval ψ y = 0 := fun y hy ↦ by
    rw [schwartzEval_schwartzConvKernel]
    have hge1 : 1 ≤ koranyiNorm (dilation t⁻¹ (y⁻¹ * x)) := by
      rw [koranyiNorm_dilation, abs_of_pos (inv_pos.mpr ht)]
      have hkn : t ≤ koranyiNorm (y⁻¹ * x) := by
        have : t ≤ dist y x := by linarith
        rwa [dist_def] at this
      calc (1 : ℝ) = t⁻¹ * t := (inv_mul_cancel₀ ht.ne').symm
        _ ≤ t⁻¹ * koranyiNorm (y⁻¹ * x) :=
            mul_le_mul_of_nonneg_left hkn (inv_nonneg.mpr ht.le)
    rw [koranyiMollifier_eq_zero_of_one_le n hge1, mul_zero]
  have hfun_eq : (fun v : Euc n ↦ schwartzEval ψ (x * dilation t ((euclidCoords n).symm v))) =
      (t ^ (-(homogDim n : ℝ))) •
        ((Φ : Euc n → ℂ) ∘
          fun v ↦ (-ContinuousLinearMap.id ℝ (Euc n)) v + (0 : Euc n)) := by
    funext v
    simp only [ψ, schwartzEval_schwartzConvKernel, Pi.smul_apply, Function.comp_apply,
      Complex.real_smul, neg_apply, ContinuousLinearMap.id_apply, add_zero]
    congr 1
    let u := (euclidCoords n).symm v
    have harg : (x * dilation t u)⁻¹ * x = (dilation t u)⁻¹ := by group
    rw [harg, map_inv, dilation_dilation, inv_mul_cancel₀ ht.ne', dilation_one,
      MonoidHom.id_apply, schwartzEval_def, euclidCoords_inv, (euclidCoords n).apply_symm_apply]
  have hderiv : ∀ k ≤ N, ∀ w : CRHeisenberg n, koranyiNorm w ≤ 2 →
      ‖iteratedFDeriv ℝ k (fun v : Euc n ↦
          schwartzEval ψ (x * dilation t ((euclidCoords n).symm v))) (euclidCoords n w)‖ ≤
        t ^ (-(homogDim n : ℝ)) * MΦ := by
    intro k hk w _
    rw [hfun_eq, iteratedFDeriv_const_smul_apply
      (((Φ.smooth ⊤).comp ((-ContinuousLinearMap.id ℝ (Euc n)).contDiff.add
        contDiff_const)).of_le (by simp)).contDiffAt,
      norm_smul, Real.norm_of_nonneg (Real.rpow_pos_of_pos ht _).le]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos ht _).le
    have h1 := norm_iteratedFDeriv_comp_affine_le (Φ.smooth ⊤)
      (-ContinuousLinearMap.id ℝ (Euc n)) (0 : Euc n) k (euclidCoords n w)
    have hL : ‖-ContinuousLinearMap.id ℝ (Euc n)‖ ≤ 1 := by
      rw [norm_neg]; exact ContinuousLinearMap.norm_id_le
    have h2 : ‖iteratedFDeriv ℝ k (Φ : Euc n → ℂ)
        ((-ContinuousLinearMap.id ℝ (Euc n)) (euclidCoords n w) + 0)‖ ≤ MΦ := by
      let y := (euclidCoords n).symm ((-ContinuousLinearMap.id ℝ (Euc n)) (euclidCoords n w) + 0)
      have hfun : schwartzEval Φ ∘ (euclidCoords n).symm = (Φ : Euc n → ℂ) :=
        funext (schwartzEval_comp_euclidCoords_symm Φ)
      have hmul := mul_norm_iteratedFDeriv_le_heisenbergSchwartzNorm hk Φ y
      have hge1 : (1 : ℝ) ≤ (1 + koranyiNorm y) ^ N :=
        one_le_pow₀ (by linarith [koranyiNorm_nonneg y])
      have hle : ‖iteratedFDeriv ℝ k (Φ : Euc n → ℂ) (euclidCoords n y)‖ ≤
          heisenbergSchwartzNorm n N Φ := by
        rw [← hfun]
        calc ‖iteratedFDeriv ℝ k (schwartzEval Φ ∘ (euclidCoords n).symm)
                (euclidCoords n y)‖
            = 1 * ‖iteratedFDeriv ℝ k (schwartzEval Φ ∘ (euclidCoords n).symm)
                (euclidCoords n y)‖ := (one_mul _).symm
          _ ≤ (1 + koranyiNorm y) ^ N *
                ‖iteratedFDeriv ℝ k (schwartzEval Φ ∘ (euclidCoords n).symm)
                  (euclidCoords n y)‖ :=
              mul_le_mul_of_nonneg_right hge1 (norm_nonneg _)
          _ ≤ heisenbergSchwartzNorm n N Φ := hmul
      rw [(euclidCoords n).apply_symm_apply] at hle
      dsimp [MΦ]; linarith
    calc ‖iteratedFDeriv ℝ k (fun w_1 ↦ (Φ : Euc n → ℂ)
            ((-ContinuousLinearMap.id ℝ (Euc n)) w_1 + 0)) (euclidCoords n w)‖
        ≤ ‖iteratedFDeriv ℝ k (Φ : Euc n → ℂ)
            ((-ContinuousLinearMap.id ℝ (Euc n)) (euclidCoords n w) + 0)‖ *
            ‖-ContinuousLinearMap.id ℝ (Euc n)‖ ^ k := h1
      _ ≤ MΦ * 1 ^ k := mul_le_mul h2 (pow_le_pow_left₀ (norm_nonneg _) hL k)
            (pow_nonneg (norm_nonneg _) _) hMΦ_pos.le
      _ = MΦ := by rw [one_pow, mul_one]
  have hsn := hrec x x_star ht hdist_x ψ hsupp (B := t ^ (-(homogDim n : ℝ)) * MΦ)
    (by positivity) hderiv
  have hpair := enorm_apply_le_grandMaximalFn N f x_star ht ψ
  have hcancel : t ^ homogDim n * t ^ (-(homogDim n : ℝ)) = 1 := by
    rw [← Real.rpow_natCast t (homogDim n), ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
  calc ‖f ψ‖ₑ
      ≤ ENNReal.ofReal (t ^ homogDim n *
            heisenbergSchwartzNorm n N (recenterSchwartz x_star ht ψ)) *
          grandMaximalFn n N f x_star := hpair
    _ ≤ ENNReal.ofReal (t ^ homogDim n * (Crec * (t ^ (-(homogDim n : ℝ)) * MΦ))) *
          ENNReal.ofReal lam := by gcongr
    _ = ENNReal.ofReal ((t ^ homogDim n * t ^ (-(homogDim n : ℝ))) * (Crec * MΦ) * lam) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ = ENNReal.ofReal (Crec * MΦ * lam) := by rw [hcancel, one_mul]

private lemma one_le_two_pow_mul_whitneyTailSum {n s : ℕ} {Ω : Set (CRHeisenberg n)}
    (W : WhitneyCover n Ω) {x : CRHeisenberg n} (hx : x ∈ Ω) :
    (1 : ℝ≥0∞) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (homogDim n + s + 1)) * whitneyTailSum n s W x := by
  obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (W.cover hx)
  have hr₀ : 0 < W.radius i₀ := W.radius_pos i₀
  have hd : dist x (W.center i₀) < W.radius i₀ := Metric.mem_ball.mp hi₀
  have hratio : (1 / 2 : ℝ) ≤ W.radius i₀ / (W.radius i₀ + dist x (W.center i₀)) := by
    rw [div_le_div_iff₀ two_pos (by linarith [dist_nonneg (x := x) (y := W.center i₀)])]
    linarith
  have hterm : ENNReal.ofReal ((1 / 2 : ℝ) ^ (homogDim n + s + 1)) ≤
      whitneyTailSum n s W x := by
    rw [whitneyTailSum_def]
    refine le_trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by norm_num) hratio _)) ?_
    exact le_tsum (fun i ↦ ENNReal.ofReal
      ((W.radius i / (W.radius i + dist x (W.center i))) ^ (homogDim n + s + 1))) i₀
  calc (1 : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ (homogDim n + s + 1) *
          (1 / 2 : ℝ) ^ (homogDim n + s + 1)) := by
        rw [← mul_pow]; norm_num
    _ = ENNReal.ofReal ((2 : ℝ) ^ (homogDim n + s + 1)) *
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (homogDim n + s + 1)) :=
        ENNReal.ofReal_mul (by positivity)
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (homogDim n + s + 1)) * whitneyTailSum n s W x := by gcongr

end LocalHelpers

/-! ### 3. Pointwise and $L^2$ Radial Maximal Estimates for `czGoodDist` -/

section RadialMaximalGood

/-- **Pointwise radial maximal estimate for the Calderón–Zygmund good distribution**:
- on $\Omega_\lambda$: $M_\Phi g(x) \le C\,\lambda\,H(x)$;
- on $\Omega_\lambda^c$: $M_\Phi g(x) \le C\,M_N f(x) + C\,\lambda\,H(x)$. -/
theorem exists_radialMaximalFn_czGoodDist_le (n s N : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {f : TemperedDist n} {lam : ℝ} (hlam : 0 < lam)
        (W : WhitneyCover n (grandLevelSet n N f lam))
        (hΩ : HomogeneousGroup.haarMeasure (CRHeisenberg n) (grandLevelSet n N f lam) < ⊤)
        (x : CRHeisenberg n),
        (x ∈ grandLevelSet n N f lam →
          radialMaximalFn n (czGoodDist n s N hlam W hΩ) x ≤
            ENNReal.ofReal (C * lam) * whitneyTailSum n s W x) ∧
        (x ∉ grandLevelSet n N f lam →
          radialMaximalFn n (czGoodDist n s N hlam W hΩ) x ≤
            ENNReal.ofReal C * grandMaximalFn n N f x +
              ENNReal.ofReal (C * lam) * whitneyTailSum n s W x) := by
  obtain ⟨Cp, hCp, hCp_bnd⟩ := exists_czPoly_norm_bound n s N
  obtain ⟨Cf, hCf, hCf_bnd⟩ := norm_distConv_f_le_of_six_radius_lt n N
  obtain ⟨C3, hC3, hC3_bnd⟩ := exists_norm_distConv_czBadPiece_le_of_three_radius_lt n s N
  obtain ⟨Cfar, hCfar, hCfar_bnd⟩ := exists_radialMaximalFn_czBadPiece_far n s N
  obtain ⟨Crad, hCrad, hCrad_bnd⟩ := radialMaximalFn_le_grandMaximalFn n N
  let K2 : ℝ := (2 : ℝ) ^ (homogDim n + s + 1)
  let C1 : ℝ := (Cp + Cf + (whitneyFiveOverlapBound n : ℝ) * C3) * K2 + Cfar
  let C : ℝ := max C1 (max Crad Cfar)
  have hC_pos : 0 < C := lt_of_lt_of_le (by dsimp [C1, K2]; positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun {f} {lam} hlam W hΩ x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
  · -- Case 1: `x ∈ Ω`
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (W.cover hx)
    have hr₀ : 0 < W.radius i₀ := W.radius_pos i₀
    have htail1 := one_le_two_pow_mul_whitneyTailSum (s := s) W hx
    rw [radialMaximalFn_def]
    refine iSup_le fun t_sub ↦ ?_
    let t := t_sub.1
    have ht : 0 < t := t_sub.2
    let ψ := schwartzConvKernel (koranyiMollifier n) ht x
    by_cases htle : t ≤ 6 * W.radius i₀
    · -- Subcase A: `t ≤ 6 r_{i₀}` — exact cancellation of `f ψ`
      rw [distConv_def, czGoodDist_convKernel_eq_sum_of_le n s N hlam W hΩ i₀ hi₀ ht htle]
      let F := (finite_ball_intersect_whitney W i₀ hi₀ htle).toFinset
      let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
      have hpt : ∀ y : CRHeisenberg n,
          ‖(∑ i ∈ F, czPoly n s W f i y * (W.pou i y : ℂ)) * schwartzEval ψ y‖ ≤
            (Cp * lam) * ‖schwartzEval ψ y‖ := fun y ↦ by
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc ‖∑ i ∈ F, czPoly n s W f i y * (W.pou i y : ℂ)‖
            ≤ ∑ i ∈ F, ‖czPoly n s W f i y * (W.pou i y : ℂ)‖ := norm_sum_le _ _
          _ ≤ ∑ i ∈ F, (Cp * lam) * W.pou i y := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              by_cases hy : y ∈ Metric.ball (W.center i) (2 * W.radius i)
              · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (W.pou_nonneg i y)]
                exact mul_le_mul_of_nonneg_right
                  (hCp_bnd hlam W i y (le_of_lt (Metric.mem_ball.mp hy))) (W.pou_nonneg i y)
              · rw [W.pou_eq_zero_of_notMem i hy, Complex.ofReal_zero, mul_zero,
                  norm_zero, mul_zero]
          _ = (Cp * lam) * ∑ i ∈ F, W.pou i y := (Finset.mul_sum _ _ _).symm
          _ ≤ (Cp * lam) * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              by_cases hyΩ : y ∈ grandLevelSet n N f lam
              · have hsumm_pou : Summable (fun i : W.idx ↦ W.pou i y) := by
                  refine summable_of_ne_finset_zero (s := (W.overlap_five_finite y hyΩ).toFinset)
                    fun i hi ↦ ?_
                  apply W.pou_eq_zero_of_notMem i
                  intro hyi; apply hi
                  rw [Set.Finite.mem_toFinset]
                  exact Metric.ball_subset_ball (by linarith [W.radius_pos i]) hyi
                calc ∑ i ∈ F, W.pou i y
                    ≤ ∑' i : W.idx, W.pou i y :=
                      hsumm_pou.sum_le_tsum F fun i _ ↦ W.pou_nonneg i y
                  _ = 1 := W.tsum_pou_eq_one hyΩ
              · have hzero : ∑ i ∈ F, W.pou i y = 0 := Finset.sum_eq_zero fun i _ ↦
                  W.pou_eq_zero_of_notMem i (fun hyi ↦ hyΩ (W.ball_two_subset i hyi))
                linarith
          _ = Cp * lam := mul_one _
      have hint_lhs : Integrable
          (fun y ↦ ‖(∑ i ∈ F, czPoly n s W f i y * (W.pou i y : ℂ)) *
            schwartzEval ψ y‖) μ := by
        have hcont : Continuous (fun y ↦
            (∑ i ∈ F, czPoly n s W f i y * (W.pou i y : ℂ)) * schwartzEval ψ y) :=
          (continuous_finsetSum F fun i _ ↦
            (continuous_of_mem_homogPolySubmodule (czPoly_mem n s W f i)).mul
              (Complex.continuous_ofReal.comp (continuous_pou W i))).mul
            (continuous_schwartzEval ψ)
        exact ((integrable_schwartzEval ψ).norm.const_mul (Cp * lam)).mono'
          hcont.norm.aestronglyMeasurable (.of_forall fun y ↦ by
            rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt y)
      let gF : CRHeisenberg n → ℂ := fun y ↦
        (∑ i ∈ F, czPoly n s W f i y * (W.pou i y : ℂ)) * schwartzEval ψ y
      have hnorm : ‖∫ y, gF y ∂μ‖ ≤ Cp * lam := by
        calc ‖∫ y, gF y ∂μ‖
            ≤ ∫ y, ‖gF y‖ ∂μ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ y, (Cp * lam) * ‖schwartzEval ψ y‖ ∂μ :=
              integral_mono hint_lhs ((integrable_schwartzEval ψ).norm.const_mul _) hpt
          _ = (Cp * lam) * ∫ y, ‖schwartzEval ψ y‖ ∂μ := integral_const_mul _ _
          _ = Cp * lam := by rw [integral_norm_schwartzConvKernel_koranyiMollifier n ht x, mul_one]
      calc ‖∫ y, gF y ∂μ‖ₑ
          ≤ ENNReal.ofReal (Cp * lam) := by
            rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hnorm
        _ = ENNReal.ofReal (Cp * lam) * 1 := (mul_one _).symm
        _ ≤ ENNReal.ofReal (Cp * lam) * (ENNReal.ofReal K2 * whitneyTailSum n s W x) := by
            gcongr
        _ = ENNReal.ofReal ((Cp * K2) * lam) * whitneyTailSum n s W x := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; ring
        _ ≤ ENNReal.ofReal (C * lam) * whitneyTailSum n s W x := by
            gcongr
            refine le_trans ?_ (le_max_left _ _)
            dsimp [C1, K2]
            have h1 : 0 ≤ Cf := hCf.le
            have h2 : 0 ≤ (whitneyFiveOverlapBound n : ℝ) * C3 := by positivity
            have h3 : 0 ≤ K2 := by dsimp [K2]; positivity
            have h4 : 0 ≤ Cfar := hCfar.le
            nlinarith
    · -- Subcase B: `6 r_{i₀} < t` — split `b = ∑_{i ∈ S_x} b_i + ∑_{i ∉ S_x} b_i`
      have hgt : 6 * W.radius i₀ < t := not_le.mp htle
      rw [distConv_def, czGoodDist_apply, czBadSum_apply]
      have hf_le : ‖f ψ‖ₑ ≤ ENNReal.ofReal (Cf * lam) := by
        simpa [distConv_def] using hCf_bnd hlam W i₀ x hi₀ ht hgt
      let Sx : Finset W.idx := (W.overlap_five_finite x hx).toFinset
      have hsumm_b : Summable (fun i : W.idx ↦ ‖czBadPiece n s W f i ψ‖) :=
        summable_norm_czBadPiece n s N hlam W hΩ ψ
      have hbad_le : ‖∑' i : W.idx, czBadPiece n s W f i ψ‖ₑ ≤
          ∑' i : W.idx, ‖czBadPiece n s W f i ψ‖ₑ := by
        rw [← ofReal_norm]
        have h1 := norm_tsum_le_tsum_norm hsumm_b
        calc ENNReal.ofReal ‖∑' i : W.idx, czBadPiece n s W f i ψ‖
            ≤ ENNReal.ofReal (∑' i : W.idx, ‖czBadPiece n s W f i ψ‖) :=
              ENNReal.ofReal_le_ofReal h1
          _ = ∑' i : W.idx, ENNReal.ofReal ‖czBadPiece n s W f i ψ‖ :=
              ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsumm_b
          _ = ∑' i : W.idx, ‖czBadPiece n s W f i ψ‖ₑ := by simp_rw [ofReal_norm]
      have hbad_clean : ∑' i : W.idx, ‖czBadPiece n s W f i ψ‖ₑ ≤
          ENNReal.ofReal (((whitneyFiveOverlapBound n : ℝ) * C3) * lam) +
            ENNReal.ofReal (Cfar * lam) * whitneyTailSum n s W x := by
        let indSx : W.idx → ℝ≥0∞ :=
          Set.indicator (Sx : Set W.idx) (fun _ ↦ ENNReal.ofReal (C3 * lam))
        have hpt_clean : ∀ i : W.idx, ‖czBadPiece n s W f i ψ‖ₑ ≤
            indSx i +
              ENNReal.ofReal (Cfar * lam) *
                ENNReal.ofReal ((W.radius i / (W.radius i + dist x (W.center i))) ^
                  (homogDim n + s + 1)) := by
          intro i
          by_cases h4 : x ∈ Metric.ball (W.center i) (4 * W.radius i)
          · have hi : i ∈ (Sx : Set W.idx) := by
              rw [Finset.mem_coe, Set.Finite.mem_toFinset]
              exact Metric.ball_subset_ball (by linarith [W.radius_pos i]) h4
            have hind_eq : indSx i = ENNReal.ofReal (C3 * lam) := Set.indicator_of_mem hi _
            rw [hind_eq]
            have h3r : 3 * W.radius i < t := by
              obtain ⟨x_star, hx_star_not, hx_star_dist⟩ := W.exists_compl_near i₀
              have hinfi : Metric.infDist (W.center i) (grandLevelSet n N f lam)ᶜ ≤
                  dist (W.center i) x_star := Metric.infDist_le_dist_of_mem hx_star_not
              have h1 : dist x (W.center i) < 4 * W.radius i := Metric.mem_ball.mp h4
              have h2 : dist x (W.center i₀) < W.radius i₀ := Metric.mem_ball.mp hi₀
              have htri1 := dist_triangle (W.center i) x x_star
              have htri2 := dist_triangle x (W.center i₀) x_star
              rw [dist_comm (W.center i) x] at htri1
              have hreqi := W.radius_eq i
              linarith
            refine le_trans ?_ le_self_add
            simpa [distConv_def] using hC3_bnd hlam W i x h4 ht h3r
          · refine le_trans ?_ le_add_self
            rw [← ENNReal.ofReal_mul (by positivity)]
            calc ‖czBadPiece n s W f i ψ‖ₑ
                = ‖distConv (czBadPiece n s W f i) (koranyiMollifier n) ht x‖ₑ := by
                  rw [distConv_def]
              _ ≤ radialMaximalFn n (czBadPiece n s W f i) x :=
                  enorm_distConv_koranyiMollifier_le_radialMaximalFn _ ht x
              _ ≤ ENNReal.ofReal (Cfar * lam *
                    (W.radius i / (W.radius i + dist x (W.center i))) ^ (homogDim n + s + 1)) :=
                  hCfar_bnd hlam W i x h4
        calc ∑' i : W.idx, ‖czBadPiece n s W f i ψ‖ₑ
            ≤ ∑' i : W.idx, (indSx i +
                ENNReal.ofReal (Cfar * lam) *
                  ENNReal.ofReal ((W.radius i / (W.radius i + dist x (W.center i))) ^
                    (homogDim n + s + 1))) := tsum_le_tsum hpt_clean
          _ = (∑' i : W.idx, indSx i) +
                ENNReal.ofReal (Cfar * lam) * whitneyTailSum n s W x := by
              rw [CompleteLattice.summable.tsum_add CompleteLattice.summable, ENNReal.tsum_mul_left,
                whitneyTailSum_def]
          _ ≤ ENNReal.ofReal (((whitneyFiveOverlapBound n : ℝ) * C3) * lam) +
                ENNReal.ofReal (Cfar * lam) * whitneyTailSum n s W x := by
              gcongr
              have hts : ∑' i : W.idx, indSx i = ∑ i ∈ Sx, indSx i :=
                tsum_eq_sum fun i hi ↦ Set.indicator_of_notMem (by simpa using hi) _
              rw [hts]
              have heq :
                  ∑ i ∈ Sx, indSx i = (Sx.card : ℝ≥0∞) * ENNReal.ofReal (C3 * lam) := by
                rw [Finset.sum_congr rfl (fun i hi ↦ Set.indicator_of_mem (by simpa using hi) _),
                  Finset.sum_const, nsmul_eq_mul]
              rw [heq]
              have hcard : (Sx.card : ℝ≥0∞) ≤
                  ENNReal.ofReal (whitneyFiveOverlapBound n : ℝ) := by
                rw [ENNReal.ofReal_natCast]
                exact Nat.cast_le.mpr (W.overlap_five_card_le x hx)
              calc (Sx.card : ℝ≥0∞) * ENNReal.ofReal (C3 * lam)
                  ≤ ENNReal.ofReal (whitneyFiveOverlapBound n : ℝ) *
                      ENNReal.ofReal (C3 * lam) := by gcongr
                _ = ENNReal.ofReal (((whitneyFiveOverlapBound n : ℝ) * C3) * lam) := by
                    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      calc ‖f ψ - ∑' i : W.idx, czBadPiece n s W f i ψ‖ₑ
          ≤ ‖f ψ‖ₑ + ‖∑' i : W.idx, czBadPiece n s W f i ψ‖ₑ := eNorm_sub_le
        _ ≤ ENNReal.ofReal (Cf * lam) +
              (ENNReal.ofReal (((whitneyFiveOverlapBound n : ℝ) * C3) * lam) +
                ENNReal.ofReal (Cfar * lam) * whitneyTailSum n s W x) :=
            add_le_add hf_le (hbad_le.trans hbad_clean)
        _ = ENNReal.ofReal ((Cf + (whitneyFiveOverlapBound n : ℝ) * C3) * lam) * 1 +
              ENNReal.ofReal (Cfar * lam) * whitneyTailSum n s W x := by
            rw [← add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity), mul_one]
            congr 2; ring
        _ ≤ ENNReal.ofReal ((Cf + (whitneyFiveOverlapBound n : ℝ) * C3) * lam) *
              (ENNReal.ofReal K2 * whitneyTailSum n s W x) +
              ENNReal.ofReal (Cfar * lam) * whitneyTailSum n s W x := by gcongr
        _ = ENNReal.ofReal (((Cf + (whitneyFiveOverlapBound n : ℝ) * C3) * K2 + Cfar) * lam) *
              whitneyTailSum n s W x := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← add_mul,
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 2; ring
        _ ≤ ENNReal.ofReal (C * lam) * whitneyTailSum n s W x := by
            gcongr
            refine le_trans ?_ (le_max_left _ _)
            dsimp [C1, K2]
            have h1 : 0 ≤ Cp := hCp.le
            have h2 : 0 ≤ K2 := by dsimp [K2]; positivity
            nlinarith
  · -- Case 2: `x ∉ Ω`
    rw [radialMaximalFn_def]
    refine iSup_le fun t_sub ↦ ?_
    let t := t_sub.1
    have ht : 0 < t := t_sub.2
    let ψ := schwartzConvKernel (koranyiMollifier n) ht x
    rw [distConv_def, czGoodDist_apply, czBadSum_apply]
    have hf_le : ‖f ψ‖ₑ ≤ ENNReal.ofReal Crad * grandMaximalFn n N f x := by
      calc ‖f ψ‖ₑ = ‖distConv f (koranyiMollifier n) ht x‖ₑ := by rw [distConv_def]
        _ ≤ radialMaximalFn n f x := enorm_distConv_koranyiMollifier_le_radialMaximalFn f ht x
        _ ≤ ENNReal.ofReal Crad * grandMaximalFn n N f x := hCrad_bnd f x
    have hsumm_b : Summable (fun i : W.idx ↦ ‖czBadPiece n s W f i ψ‖) :=
      summable_norm_czBadPiece n s N hlam W hΩ ψ
    have hbad_le : ‖∑' i : W.idx, czBadPiece n s W f i ψ‖ₑ ≤
        ENNReal.ofReal (Cfar * lam) * whitneyTailSum n s W x := by
      rw [← ofReal_norm]
      calc ENNReal.ofReal ‖∑' i : W.idx, czBadPiece n s W f i ψ‖
          ≤ ENNReal.ofReal (∑' i : W.idx, ‖czBadPiece n s W f i ψ‖) :=
            ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hsumm_b)
        _ = ∑' i : W.idx, ‖czBadPiece n s W f i ψ‖ₑ := by
            rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsumm_b]
            simp_rw [ofReal_norm]
        _ ≤ ∑' i : W.idx, ENNReal.ofReal (Cfar * lam *
              (W.radius i / (W.radius i + dist x (W.center i))) ^ (homogDim n + s + 1)) := by
            refine tsum_le_tsum fun i ↦ ?_
            have hnot4 : x ∉ Metric.ball (W.center i) (4 * W.radius i) := fun h4 ↦
              hx (W.ball_four_subset i h4)
            calc ‖czBadPiece n s W f i ψ‖ₑ
                = ‖distConv (czBadPiece n s W f i) (koranyiMollifier n) ht x‖ₑ := by
                  rw [distConv_def]
              _ ≤ radialMaximalFn n (czBadPiece n s W f i) x :=
                  enorm_distConv_koranyiMollifier_le_radialMaximalFn _ ht x
              _ ≤ ENNReal.ofReal (Cfar * lam *
                    (W.radius i / (W.radius i + dist x (W.center i))) ^ (homogDim n + s + 1)) :=
                  hCfar_bnd hlam W i x hnot4
        _ = ENNReal.ofReal (Cfar * lam) * whitneyTailSum n s W x := by
            rw [whitneyTailSum_def, ← ENNReal.tsum_mul_left]
            refine tsum_congr fun i ↦ ENNReal.ofReal_mul (by positivity)
    calc ‖f ψ - ∑' i : W.idx, czBadPiece n s W f i ψ‖ₑ
        ≤ ‖f ψ‖ₑ + ‖∑' i : W.idx, czBadPiece n s W f i ψ‖ₑ := eNorm_sub_le
      _ ≤ ENNReal.ofReal Crad * grandMaximalFn n N f x +
            ENNReal.ofReal (Cfar * lam) * whitneyTailSum n s W x := add_le_add hf_le hbad_le
      _ ≤ ENNReal.ofReal C * grandMaximalFn n N f x +
            ENNReal.ofReal (C * lam) * whitneyTailSum n s W x := by
          gcongr
          · exact le_trans (le_max_left _ _) (le_max_right _ _)
          · exact le_trans (le_max_right _ _) (le_max_right _ _)

/-- **$L^2$ radial maximal bound for the Calderón–Zygmund good distribution**:
$\int_{\mathbb{H}^n} M_\Phi g_\lambda(x)^2\,dV(x) \le C\,\lambda^{2-p}\,\|f\|_{H^p}^p$. -/
theorem exists_lintegral_sq_radialMaximalFn_czGoodDist_le (n s : ℕ) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {f : TemperedDist n} (hf : MemHardySpace n p f) {lam : ℝ} (hlam : 0 < lam)
        (W : WhitneyCover n (grandLevelSet n (hardySchwartzOrder n p) f lam)),
        ∫⁻ x : CRHeisenberg n,
            radialMaximalFn n
              (czGoodDist n s (hardySchwartzOrder n p) hlam W
                (measure_grandLevelSet_lt_top hf hlam))
              x ^ (2 : ℝ) ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) ≤
          ENNReal.ofReal (C * lam ^ (2 - p) * hardyQuasiNorm n p f ^ p) := by
  let N := hardySchwartzOrder n p
  obtain ⟨Cg, hCg, hCg_bnd⟩ := exists_radialMaximalFn_czGoodDist_le n s N
  obtain ⟨Ct, hCt, hCt_bnd⟩ := lintegral_whitneyTailSum_sq_le n s
  let C : ℝ := 4 * Cg ^ 2 * (1 + Ct)
  refine ⟨C, by dsimp [C]; positivity, fun {f} hf {lam} hlam W ↦ ?_⟩
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let Ω := grandLevelSet n N f lam
  let hΩ := measure_grandLevelSet_lt_top hf hlam
  let g := czGoodDist n s N hlam W hΩ
  have h2_eq : ∀ a : ℝ≥0∞, a ^ (2 : ℝ) = a ^ (2 : ℕ) := fun a ↦ by
    rw [← ENNReal.rpow_natCast]; norm_num
  have hsq_add :
      ∀ a b : ℝ≥0∞, (a + b) ^ (2 : ℝ) ≤ 4 * a ^ (2 : ℝ) + 4 * b ^ (2 : ℝ) := by
    intro a b
    rw [h2_eq, h2_eq, h2_eq]
    rcases le_total a b with hab | hba
    · calc (a + b) ^ 2 ≤ (b + b) ^ 2 := by gcongr
        _ = 4 * b ^ 2 := by ring
        _ ≤ 4 * a ^ 2 + 4 * b ^ 2 := le_add_self
    · calc (a + b) ^ 2 ≤ (a + a) ^ 2 := by gcongr
        _ = 4 * a ^ 2 := by ring
        _ ≤ 4 * a ^ 2 + 4 * b ^ 2 := le_self_add
  have hpt : ∀ x : CRHeisenberg n,
      radialMaximalFn n g x ^ (2 : ℝ) ≤
        4 * (ENNReal.ofReal Cg * Ωᶜ.indicator (grandMaximalFn n N f) x) ^ (2 : ℝ) +
          4 * (ENNReal.ofReal (Cg * lam) * whitneyTailSum n s W x) ^ (2 : ℝ) := by
    intro x
    by_cases hx : x ∈ Ω
    · have h1 := (hCg_bnd hlam W hΩ x).1 hx
      calc radialMaximalFn n g x ^ (2 : ℝ)
          ≤ (ENNReal.ofReal (Cg * lam) * whitneyTailSum n s W x) ^ (2 : ℝ) := by gcongr
        _ ≤ 4 * (ENNReal.ofReal (Cg * lam) * whitneyTailSum n s W x) ^ (2 : ℝ) := by
            conv_lhs =>
              rw [← one_mul ((ENNReal.ofReal (Cg * lam) * whitneyTailSum n s W x) ^ (2 : ℝ))]
            gcongr; norm_num
        _ ≤ _ := le_add_self
    · have h1 := (hCg_bnd hlam W hΩ x).2 hx
      have hind : Ωᶜ.indicator (grandMaximalFn n N f) x = grandMaximalFn n N f x :=
        Set.indicator_of_mem hx _
      rw [hind]
      exact (ENNReal.rpow_le_rpow h1 (by norm_num)).trans (hsq_add _ _)
  have hfn : 0 ≤ hardyQuasiNorm n p f ^ p :=
    Real.rpow_nonneg (hardyQuasiNorm_nonneg n p f) p
  have hterm1 :
      ∫⁻ x, (ENNReal.ofReal Cg * Ωᶜ.indicator (grandMaximalFn n N f) x) ^ (2 : ℝ) ∂μ ≤
        ENNReal.ofReal (Cg ^ 2 * lam ^ (2 - p) * hardyQuasiNorm n p f ^ p) := by
    have hpt1 : ∀ x : CRHeisenberg n,
        (ENNReal.ofReal Cg * Ωᶜ.indicator (grandMaximalFn n N f) x) ^ (2 : ℝ) ≤
          ENNReal.ofReal (Cg ^ 2 * lam ^ (2 - p)) * (grandMaximalFn n N f x) ^ p := by
      intro x
      by_cases hx : x ∈ Ω
      · have h0 : Ωᶜ.indicator (grandMaximalFn n N f) x = 0 :=
          Set.indicator_of_notMem (by simp [hx]) _
        rw [h0, mul_zero, ENNReal.zero_rpow_of_pos two_pos]; exact bot_le
      · have hle : grandMaximalFn n N f x ≤ ENNReal.ofReal lam :=
          not_lt.mp (mem_grandLevelSet_iff.not.mp hx)
        rw [Set.indicator_of_mem hx, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
        have hrpow_split : (grandMaximalFn n N f x) ^ (2 : ℝ) =
            (grandMaximalFn n N f x) ^ (2 - p) * (grandMaximalFn n N f x) ^ p := by
          have h2p : (2 : ℝ) = (2 - p) + p := by ring
          have h2p_nn : (0 : ℝ) ≤ 2 - p := by linarith
          conv_lhs => rw [h2p]
          exact ENNReal.rpow_add_of_nonneg (2 - p) p h2p_nn hp0.le
        rw [hrpow_split, ← mul_assoc]
        have hCg2 : ENNReal.ofReal Cg ^ (2 : ℝ) = ENNReal.ofReal (Cg ^ 2) := by
          rw [h2_eq, ← ENNReal.ofReal_pow hCg.le]
        have hlam2p : (grandMaximalFn n N f x) ^ (2 - p) ≤ ENNReal.ofReal (lam ^ (2 - p)) := by
          rw [← ENNReal.ofReal_rpow_of_pos hlam]
          exact ENNReal.rpow_le_rpow hle (by linarith)
        calc ENNReal.ofReal Cg ^ (2 : ℝ) * (grandMaximalFn n N f x) ^ (2 - p) *
                (grandMaximalFn n N f x) ^ p
            ≤ ENNReal.ofReal (Cg ^ 2) * ENNReal.ofReal (lam ^ (2 - p)) *
                (grandMaximalFn n N f x) ^ p := by rw [hCg2]; gcongr
          _ = ENNReal.ofReal (Cg ^ 2 * lam ^ (2 - p)) * (grandMaximalFn n N f x) ^ p := by
              rw [← ENNReal.ofReal_mul (by positivity)]
    calc ∫⁻ x, (ENNReal.ofReal Cg * Ωᶜ.indicator (grandMaximalFn n N f) x) ^ (2 : ℝ) ∂μ
        ≤ ∫⁻ x, ENNReal.ofReal (Cg ^ 2 * lam ^ (2 - p)) *
            (grandMaximalFn n N f x) ^ p ∂μ := lintegral_mono hpt1
      _ = ENNReal.ofReal (Cg ^ 2 * lam ^ (2 - p)) * ∫⁻ x, (grandMaximalFn n N f x) ^ p ∂μ :=
          lintegral_const_mul _ ((measurable_grandMaximalFn n N f).pow_const p)
      _ = ENNReal.ofReal (Cg ^ 2 * lam ^ (2 - p)) *
            ENNReal.ofReal (hardyQuasiNorm n p f ^ p) := by
          rw [← hardyQuasiNorm_rpow_p hf]
      _ = ENNReal.ofReal (Cg ^ 2 * lam ^ (2 - p) * hardyQuasiNorm n p f ^ p) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
  have hterm2 : ∫⁻ x, (ENNReal.ofReal (Cg * lam) * whitneyTailSum n s W x) ^ (2 : ℝ) ∂μ ≤
      ENNReal.ofReal (Cg ^ 2 * Ct * lam ^ (2 - p) * hardyQuasiNorm n p f ^ p) := by
    have hrewrite : ∀ x, (ENNReal.ofReal (Cg * lam) * whitneyTailSum n s W x) ^ (2 : ℝ) =
        ENNReal.ofReal ((Cg * lam) ^ 2) * (whitneyTailSum n s W x) ^ (2 : ℕ) := fun x ↦ by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), h2_eq, h2_eq,
        ← ENNReal.ofReal_pow (by positivity)]
    simp_rw [hrewrite]
    rw [lintegral_const_mul _ ((measurable_whitneyTailSum n s W).pow_const 2)]
    have hlam_alg : (Cg * lam) ^ 2 * Ct * (hardyQuasiNorm n p f ^ p / lam ^ p) =
        Cg ^ 2 * Ct * lam ^ (2 - p) * hardyQuasiNorm n p f ^ p := by
      have hdiv : lam ^ (2 : ℝ) / lam ^ p = lam ^ (2 - p) := (Real.rpow_sub hlam 2 p).symm
      rw [Real.rpow_two] at hdiv
      calc (Cg * lam) ^ 2 * Ct * (hardyQuasiNorm n p f ^ p / lam ^ p)
          = Cg ^ 2 * Ct * (lam ^ 2 / lam ^ p) * hardyQuasiNorm n p f ^ p := by ring
        _ = Cg ^ 2 * Ct * lam ^ (2 - p) * hardyQuasiNorm n p f ^ p := by rw [hdiv]
    calc ENNReal.ofReal ((Cg * lam) ^ 2) * ∫⁻ x, (whitneyTailSum n s W x) ^ 2 ∂μ
        ≤ ENNReal.ofReal ((Cg * lam) ^ 2) * (ENNReal.ofReal Ct * μ Ω) := by
          gcongr; exact hCt_bnd W
      _ ≤ ENNReal.ofReal ((Cg * lam) ^ 2) *
            (ENNReal.ofReal Ct * ENNReal.ofReal (hardyQuasiNorm n p f ^ p / lam ^ p)) := by
          gcongr; exact measure_grandLevelSet_le hf hlam
      _ = ENNReal.ofReal ((Cg * lam) ^ 2 * Ct * (hardyQuasiNorm n p f ^ p / lam ^ p)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (Cg ^ 2 * Ct * lam ^ (2 - p) * hardyQuasiNorm n p f ^ p) := by
          rw [hlam_alg]
  have hm1 : Measurable fun x ↦
      4 * (ENNReal.ofReal Cg * Ωᶜ.indicator (grandMaximalFn n N f) x) ^ (2 : ℝ) :=
    (((measurable_grandMaximalFn n N f).indicator
      (isOpen_grandLevelSet n N f lam).measurableSet.compl).const_mul _).pow_const _ |>.const_mul _
  have hm2 : Measurable fun x ↦
      4 * (ENNReal.ofReal (Cg * lam) * whitneyTailSum n s W x) ^ (2 : ℝ) :=
    (((measurable_whitneyTailSum n s W).const_mul _).pow_const _).const_mul _
  calc ∫⁻ x, radialMaximalFn n g x ^ (2 : ℝ) ∂μ
      ≤ ∫⁻ x, (4 * (ENNReal.ofReal Cg *
            Ωᶜ.indicator (grandMaximalFn n N f) x) ^ (2 : ℝ) +
          4 * (ENNReal.ofReal (Cg * lam) * whitneyTailSum n s W x) ^ (2 : ℝ)) ∂μ :=
        lintegral_mono hpt
    _ = (∫⁻ x, 4 * (ENNReal.ofReal Cg *
            Ωᶜ.indicator (grandMaximalFn n N f) x) ^ (2 : ℝ) ∂μ) +
          ∫⁻ x, 4 * (ENNReal.ofReal (Cg * lam) * whitneyTailSum n s W x) ^ (2 : ℝ) ∂μ :=
        lintegral_add_left hm1 _
    _ = 4 * (∫⁻ x, (ENNReal.ofReal Cg *
            Ωᶜ.indicator (grandMaximalFn n N f) x) ^ (2 : ℝ) ∂μ) +
          4 * ∫⁻ x, (ENNReal.ofReal (Cg * lam) * whitneyTailSum n s W x) ^ (2 : ℝ) ∂μ := by
        rw [lintegral_const_mul _ (((measurable_grandMaximalFn n N f).indicator
            (isOpen_grandLevelSet n N f lam).measurableSet.compl).const_mul _ |>.pow_const _),
          lintegral_const_mul _ (((measurable_whitneyTailSum n s W).const_mul _).pow_const _)]
    _ ≤ ENNReal.ofReal 4 * ENNReal.ofReal (Cg ^ 2 * lam ^ (2 - p) * hardyQuasiNorm n p f ^ p) +
          ENNReal.ofReal 4 *
            ENNReal.ofReal (Cg ^ 2 * Ct * lam ^ (2 - p) * hardyQuasiNorm n p f ^ p) := by
        have h4e : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
        rw [h4e]; gcongr
    _ = ENNReal.ofReal (C * lam ^ (2 - p) * hardyQuasiNorm n p f ^ p) := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; dsimp [C]; ring

end RadialMaximalGood

/-! ### 4. $L^2$-Representative and Almost-Everywhere Identities -/

section GoodFunAE

private lemma tendsto_distConv_czBadSum_zero_of_notMem (n s N : ℕ)
    {f : TemperedDist n} {lam : ℝ}
    (hlam : 0 < lam) (W : WhitneyCover n (grandLevelSet n N f lam))
    (hΩ : HomogeneousGroup.haarMeasure (CRHeisenberg n) (grandLevelSet n N f lam) < ⊤)
    {r : ℕ → ℝ} (hr : ∀ m, 0 < r m) (hr0 : Tendsto r atTop (𝓝 0))
    {x : CRHeisenberg n} (hx : x ∉ grandLevelSet n N f lam)
    (htail : whitneyTailSum n s W x < ⊤) :
    Tendsto (fun m ↦ distConv (czBadSum n s N hlam W hΩ) (koranyiMollifier n) (hr m) x)
      atTop (𝓝 0) := by
  obtain ⟨Cfar, hCfar, hCfar_bnd⟩ := exists_radialMaximalFn_czBadPiece_far n s N
  let bTerm : ℕ → W.idx → ℂ := fun m i ↦
    distConv (czBadPiece n s W f i) (koranyiMollifier n) (hr m) x
  have heq : (fun m ↦ distConv (czBadSum n s N hlam W hΩ) (koranyiMollifier n) (hr m) x) =
      fun m ↦ ∑' i : W.idx, bTerm m i := by
    funext m
    rw [distConv_def, czBadSum_apply]
    rfl
  rw [heq]
  let bound : W.idx → ℝ := fun i ↦
    Cfar * lam * (W.radius i / (W.radius i + dist x (W.center i))) ^ (homogDim n + s + 1)
  have hbound_nn : ∀ i, 0 ≤ bound i := fun i ↦ by
    dsimp [bound]
    exact mul_nonneg (by positivity)
      (pow_nonneg (div_nonneg (W.radius_pos i).le
        (add_nonneg (W.radius_pos i).le dist_nonneg)) _)
  have hsumm_bound : Summable bound := by
    have hsumm_tail : Summable (fun i : W.idx ↦
        (W.radius i / (W.radius i + dist x (W.center i))) ^ (homogDim n + s + 1)) := by
      refine summable_of_sum_le (fun i ↦ pow_nonneg (div_nonneg (W.radius_pos i).le
          (add_nonneg (W.radius_pos i).le dist_nonneg)) _)
        (c := (whitneyTailSum n s W x).toReal) fun F ↦ ?_
      have hF_e : ENNReal.ofReal (∑ i ∈ F,
          (W.radius i / (W.radius i + dist x (W.center i))) ^ (homogDim n + s + 1)) ≤
          ENNReal.ofReal (whitneyTailSum n s W x).toReal := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ pow_nonneg (div_nonneg (W.radius_pos i).le
            (add_nonneg (W.radius_pos i).le dist_nonneg)) _),
          ENNReal.ofReal_toReal htail.ne, whitneyTailSum_def]
        exact sum_le_tsum F
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hF_e
    exact hsumm_tail.mul_left (Cfar * lam)
  have hnorm_le : ∀ i m, ‖bTerm m i‖ ≤ bound i := fun i m ↦ by
    have hnot4 : x ∉ Metric.ball (W.center i) (4 * W.radius i) := fun h4 ↦
      hx (W.ball_four_subset i h4)
    have hle := (enorm_distConv_koranyiMollifier_le_radialMaximalFn
      (czBadPiece n s W f i) (hr m) x).trans (hCfar_bnd hlam W i x hnot4)
    rw [← ofReal_norm] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (hbound_nn i)).mp hle
  have hlim_each : ∀ i : W.idx, Tendsto (fun m ↦ bTerm m i) atTop (𝓝 0) := fun i ↦ by
    have hnot4 : x ∉ Metric.ball (W.center i) (4 * W.radius i) := fun h4 ↦
      hx (W.ball_four_subset i h4)
    have hd_ge : 4 * W.radius i ≤ dist x (W.center i) := by
      simpa [Metric.mem_ball, not_lt] using hnot4
    have hpos : 0 < dist x (W.center i) / 2 := by linarith [W.radius_pos i]
    have hevt : ∀ᶠ m in atTop, bTerm m i = 0 := by
      filter_upwards [hr0.eventually (Iio_mem_nhds hpos)] with m hm
      dsimp only [bTerm]
      rw [distConv_def]
      refine czBadPiece_eq_zero_of_eq_zero_on_ball n s W f i _ fun y hy ↦ ?_
      rw [schwartzEval_schwartzConvKernel]
      have hge1 : 1 ≤ koranyiNorm (dilation (r m)⁻¹ (y⁻¹ * x)) := by
        rw [koranyiNorm_dilation, abs_of_pos (inv_pos.mpr (hr m))]
        have hy_lt : dist y (W.center i) < 2 * W.radius i := Metric.mem_ball.mp hy
        have hd : r m ≤ dist y x := by
          have htri := dist_triangle x y (W.center i)
          rw [dist_comm x y] at htri
          linarith [Set.mem_Iio.mp hm]
        have hkn : r m ≤ koranyiNorm (y⁻¹ * x) := by rwa [dist_def] at hd
        calc (1 : ℝ) = (r m)⁻¹ * r m := (inv_mul_cancel₀ (hr m).ne').symm
          _ ≤ (r m)⁻¹ * koranyiNorm (y⁻¹ * x) :=
              mul_le_mul_of_nonneg_left hkn (inv_nonneg.mpr (hr m).le)
      rw [koranyiMollifier_eq_zero_of_one_le n hge1, mul_zero]
    exact tendsto_const_nhds.congr' (hevt.mono fun _ h ↦ h.symm)
  have htsum_lim := tendsto_tsum_of_dominated_convergence hsumm_bound hlim_each
    (Filter.Eventually.of_forall fun m i ↦ hnorm_le i m)
  simpa using htsum_lim

private lemma tendsto_distConv_czGoodDist_on_open (n s N : ℕ) {f : TemperedDist n} {lam : ℝ}
    (hlam : 0 < lam) (W : WhitneyCover n (grandLevelSet n N f lam))
    (hΩ : HomogeneousGroup.haarMeasure (CRHeisenberg n) (grandLevelSet n N f lam) < ⊤)
    {r : ℕ → ℝ} (hr : ∀ m, 0 < r m) (hr0 : Tendsto r atTop (𝓝 0))
    {x : CRHeisenberg n} (hx : x ∈ grandLevelSet n N f lam) :
    Tendsto (fun m ↦ distConv (czGoodDist n s N hlam W hΩ) (koranyiMollifier n) (hr m) x)
      atTop (𝓝 (∑' i : W.idx, czPoly n s W f i x * (W.pou i x : ℂ))) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (W.cover hx)
  have hr₀ : 0 < W.radius i₀ := W.radius_pos i₀
  let F := (finite_ball_intersect_whitney W i₀ hi₀ (le_refl (6 * W.radius i₀))).toFinset
  let hloc : CRHeisenberg n → ℂ := fun y ↦ ∑ i ∈ F, czPoly n s W f i y * (W.pou i y : ℂ)
  have hhloc_cont : Continuous hloc :=
    continuous_finsetSum F fun i _ ↦
      (continuous_of_mem_homogPolySubmodule (czPoly_mem n s W f i)).mul
        (Complex.continuous_ofReal.comp (continuous_pou W i))
  have hhloc_eq_x : hloc x = ∑' i : W.idx, czPoly n s W f i x * (W.pou i x : ℂ) := by
    rw [tsum_eq_sum (s := F)]
    intro i hi
    have hnot : x ∉ Metric.ball (W.center i) (2 * W.radius i) := fun hx_i ↦ by
      apply hi; rw [Set.Finite.mem_toFinset]
      exact ⟨x, Metric.mem_ball_self (by positivity), hx_i⟩
    rw [W.pou_eq_zero_of_notMem i hnot, Complex.ofReal_zero, mul_zero]
  rw [← hhloc_eq_x, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp hhloc_cont.continuousAt (ε / 2) (half_pos hε)
  let δ₀ : ℝ := min δ (6 * W.radius i₀)
  have hδ₀_pos : 0 < δ₀ := lt_min hδ_pos (by positivity)
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hr0) δ₀ hδ₀_pos
  refine ⟨M, fun m hm ↦ ?_⟩
  have hrm_lt : r m < δ₀ := by
    have h1 := hM m hm
    rw [Real.dist_eq, sub_zero, abs_of_pos (hr m)] at h1
    exact h1
  have hrm_le6 : r m ≤ 6 * W.radius i₀ := le_of_lt (lt_of_lt_of_le hrm_lt (min_le_right _ _))
  have hrm_ltδ : r m < δ := lt_of_lt_of_le hrm_lt (min_le_left _ _)
  let ψ := schwartzConvKernel (koranyiMollifier n) (hr m) x
  have hψ_zero : ∀ y : CRHeisenberg n, y ∉ Metric.ball x (r m) → schwartzEval ψ y = 0 := by
    intro y hyt
    rw [schwartzEval_schwartzConvKernel]
    have hge1 : 1 ≤ koranyiNorm (dilation (r m)⁻¹ (y⁻¹ * x)) := by
      rw [koranyiNorm_dilation, abs_of_pos (inv_pos.mpr (hr m))]
      have hge : r m ≤ dist y x := by simpa [Metric.mem_ball, not_lt] using hyt
      have hkn : r m ≤ koranyiNorm (y⁻¹ * x) := by rwa [dist_def] at hge
      calc (1 : ℝ) = (r m)⁻¹ * r m := (inv_mul_cancel₀ (hr m).ne').symm
        _ ≤ (r m)⁻¹ * koranyiNorm (y⁻¹ * x) :=
            mul_le_mul_of_nonneg_left hkn (inv_nonneg.mpr (hr m).le)
    rw [koranyiMollifier_eq_zero_of_one_le n hge1, mul_zero]
  have hconv_eq : distConv (czGoodDist n s N hlam W hΩ) (koranyiMollifier n) (hr m) x =
      ∫ y : CRHeisenberg n, hloc y * schwartzEval ψ y ∂μ := by
    rw [distConv_def, czGoodDist_convKernel_eq_sum_of_le n s N hlam W hΩ i₀ hi₀ (hr m) hrm_le6]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    by_cases hyt : y ∈ Metric.ball x (r m)
    · congr 1
      dsimp only [hloc]
      let Fm := (finite_ball_intersect_whitney W i₀ hi₀ hrm_le6).toFinset
      have hsub : Fm ⊆ F := fun i hi ↦ by
        rw [Set.Finite.mem_toFinset] at hi ⊢
        rcases hi with ⟨z, hz1, hz2⟩
        exact ⟨z, Metric.ball_subset_ball hrm_le6 hz1, hz2⟩
      refine Finset.sum_subset hsub fun i _ hiFm ↦ ?_
      have hnot : y ∉ Metric.ball (W.center i) (2 * W.radius i) := fun hyi ↦ by
        apply hiFm; rw [Set.Finite.mem_toFinset]; exact ⟨y, hyt, hyi⟩
      rw [W.pou_eq_zero_of_notMem i hnot, Complex.ofReal_zero, mul_zero]
    · have hψ0 : schwartzEval (schwartzConvKernel (koranyiMollifier n) (hr m) x) y = 0 :=
        hψ_zero y hyt
      dsimp only [ψ]
      rw [hψ0, mul_zero, mul_zero]
  have hint_ψ : ∫ y : CRHeisenberg n, schwartzEval ψ y ∂μ = 1 := by
    have h1 : ∫ y : CRHeisenberg n, schwartzEval ψ y ∂μ =
        (((r m) ^ (-(homogDim n : ℝ)) : ℝ) : ℂ) *
          ∫ y : CRHeisenberg n,
            schwartzEval (koranyiMollifier n) (dilation (r m)⁻¹ (y⁻¹ * x)) ∂μ := by
      simp_rw [ψ, schwartzEval_schwartzConvKernel]
      exact integral_const_mul _ _
    have hvar : ∫ y : CRHeisenberg n,
          schwartzEval (koranyiMollifier n) (dilation (r m)⁻¹ (y⁻¹ * x)) ∂μ =
        ∫ u : CRHeisenberg n,
          schwartzEval (koranyiMollifier n) (dilation (r m)⁻¹ u) ∂μ := by
      rw [← MeasureTheory.integral_mul_right_eq_self (μ := μ)
        (fun u ↦ schwartzEval (koranyiMollifier n) (dilation (r m)⁻¹ u)) x]
      exact MeasureTheory.integral_inv_eq_self (μ := μ)
        (fun u ↦ schwartzEval (koranyiMollifier n) (dilation (r m)⁻¹ (u * x)))
    have hdil := HomogeneousGroup.integral_comp_dilation (G := CRHeisenberg n)
      (inv_pos.mpr (hr m)) (schwartzEval (koranyiMollifier n))
    simp_rw [homogeneousGroup_dilation_eq (inv_pos.mpr (hr m)).le, homDim_eq] at hdil
    rw [h1, hvar, hdil, integral_koranyiMollifier n, Complex.real_smul, mul_one,
      ← Complex.ofReal_mul]
    have hrpow : (r m) ^ (-(homogDim n : ℝ)) * ((r m)⁻¹) ^ (-(homogDim n : ℝ)) = 1 := by
      rw [Real.inv_rpow (hr m).le, ← Real.rpow_neg (hr m).le, neg_neg, ← Real.rpow_add (hr m),
        neg_add_cancel, Real.rpow_zero]
    rw [hrpow, Complex.ofReal_one]
  have hint_hloc : Integrable (fun y ↦ hloc y * schwartzEval ψ y) μ := by
    have hsum_int : Integrable (fun y ↦ ∑ i ∈ F,
        czPoly n s W f i y * schwartzEval ψ y * (W.pou i y : ℂ)) μ :=
      integrable_finsetSum F fun i _ ↦
        integrable_mul_pou W i
          ((continuous_of_mem_homogPolySubmodule (czPoly_mem n s W f i)).mul
            (continuous_schwartzEval ψ))
    exact hsum_int.congr (.of_forall fun y ↦ by
      dsimp [hloc]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hdiff_eq : distConv (czGoodDist n s N hlam W hΩ) (koranyiMollifier n) (hr m) x - hloc x =
      ∫ y : CRHeisenberg n, (hloc y - hloc x) * schwartzEval ψ y ∂μ := by
    rw [hconv_eq]
    have hconst : hloc x = ∫ y : CRHeisenberg n, hloc x * schwartzEval ψ y ∂μ := by
      rw [integral_const_mul, hint_ψ, mul_one]
    conv_lhs => rw [hconst]
    rw [← integral_sub hint_hloc ((integrable_schwartzEval ψ).const_mul _)]
    exact integral_congr_ae (.of_forall fun y ↦ by ring)
  have hpt : ∀ y : CRHeisenberg n,
      ‖(hloc y - hloc x) * schwartzEval ψ y‖ ≤
        (ε / 2) * ‖schwartzEval ψ y‖ := fun y ↦ by
    by_cases hyt : y ∈ Metric.ball x (r m)
    · rw [norm_mul]
      have hclose : ‖hloc y - hloc x‖ < ε / 2 := by
        rw [← dist_eq_norm]
        exact hδ (lt_trans (Metric.mem_ball.mp hyt) hrm_ltδ)
      exact mul_le_mul_of_nonneg_right hclose.le (norm_nonneg _)
    · rw [hψ_zero y hyt, mul_zero, norm_zero, mul_zero]
  have hint_diff : Integrable (fun y ↦ ‖(hloc y - hloc x) * schwartzEval ψ y‖) μ :=
    ((hint_hloc.sub ((integrable_schwartzEval ψ).const_mul (hloc x))).congr
      (.of_forall fun y ↦ by dsimp only [Pi.sub_apply]; ring)).norm
  rw [dist_eq_norm, hdiff_eq]
  calc ‖∫ y : CRHeisenberg n, (hloc y - hloc x) * schwartzEval ψ y ∂μ‖
      ≤ ∫ y : CRHeisenberg n, ‖(hloc y - hloc x) * schwartzEval ψ y‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y : CRHeisenberg n, (ε / 2) * ‖schwartzEval ψ y‖ ∂μ :=
        integral_mono hint_diff ((integrable_schwartzEval ψ).norm.const_mul _) hpt
    _ = (ε / 2) * ∫ y : CRHeisenberg n, ‖schwartzEval ψ y‖ ∂μ := integral_const_mul _ _
    _ = ε / 2 := by rw [integral_norm_schwartzConvKernel_koranyiMollifier n (hr m) x, mul_one]
    _ < ε := half_lt_self hε

/-- **Existence and a.e. properties of the $L^2$-representative of the good distribution**:
for every $f \in H^p(\mathbb{H}^n)$ and $\lambda > 0$, there exists $g_0 \in L^2(\mathbb{H}^n)$
representing `czGoodDist` such that:
1. $g_0(x) = \sum_{i \in I} P_i(x)\,\eta_i(x)$ for a.e. $x \in \Omega_\lambda$;
2. $|g_0(x)| \le C\,\lambda$ for a.e. $x \notin \Omega_\lambda$;
3. $\|g_0\|_{L^2} \le C\,\lambda^{1 - p/2}\,\|f\|_{H^p}^{p/2}$. -/
theorem exists_czGoodFun (n s : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {f : TemperedDist n} (hf : MemHardySpace n p f) {lam : ℝ} (hlam : 0 < lam)
        (W : WhitneyCover n (grandLevelSet n (hardySchwartzOrder n p) f lam)),
        ∃ g₀ : CRHeisenberg n → ℂ,
          MemLp g₀ 2 (HomogeneousGroup.haarMeasure (CRHeisenberg n)) ∧
          eLpNorm g₀ 2 (HomogeneousGroup.haarMeasure (CRHeisenberg n)) ≤
            ENNReal.ofReal (C * lam ^ (1 - p / 2) * hardyQuasiNorm n p f ^ (p / 2)) ∧
          (∀ ψ : SchwartzSpace n,
            czGoodDist n s (hardySchwartzOrder n p) hlam W
                (measure_grandLevelSet_lt_top hf hlam) ψ =
              ∫ x : CRHeisenberg n, g₀ x * schwartzEval ψ x
                ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) ∧
          (∀ᵐ x ∂HomogeneousGroup.haarMeasure (CRHeisenberg n),
            x ∈ grandLevelSet n (hardySchwartzOrder n p) f lam →
              g₀ x = ∑' i : W.idx, czPoly n s W f i x * (W.pou i x : ℂ)) ∧
          (∀ᵐ x ∂HomogeneousGroup.haarMeasure (CRHeisenberg n),
            x ∉ grandLevelSet n (hardySchwartzOrder n p) f lam → ‖g₀ x‖ ≤ C * lam) := by
  let N := hardySchwartzOrder n p
  obtain ⟨Cl2, hCl2, hCl2_bnd⟩ := exists_lintegral_sq_radialMaximalFn_czGoodDist_le n s hp0 hp1
  obtain ⟨Crad, hCrad, hCrad_bnd⟩ := radialMaximalFn_le_grandMaximalFn n N
  obtain ⟨Ct1, hCt1, hCt1_bnd⟩ := lintegral_whitneyTailSum_le n s
  let C : ℝ := max (Cl2 ^ (1 / 2 : ℝ)) Crad
  have hC_pos : 0 < C := lt_of_lt_of_le hCrad (le_max_right _ _)
  refine ⟨C, hC_pos, fun {f} hf {lam} hlam W ↦ ?_⟩
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let hΩ := measure_grandLevelSet_lt_top hf hlam
  let g := czGoodDist n s N hlam W hΩ
  have hg_l2 : ∫⁻ x : CRHeisenberg n, radialMaximalFn n g x ^ (2 : ℝ) ∂μ < ⊤ :=
    (hCl2_bnd hf hlam W).trans_lt ENNReal.ofReal_lt_top
  obtain ⟨g₀, hg₀_mem, hg₀_norm, hg₀_rep⟩ :=
    exists_l2_rep_of_radialMaximal_memLp g hg_l2
  have hg₀_norm' : eLpNorm g₀ 2 μ ≤
      ENNReal.ofReal (C * lam ^ (1 - p / 2) * hardyQuasiNorm n p f ^ (p / 2)) := by
    have hnn_f : 0 ≤ hardyQuasiNorm n p f := hardyQuasiNorm_nonneg n p f
    have hfn : 0 ≤ hardyQuasiNorm n p f ^ p := Real.rpow_nonneg hnn_f p
    have halg : (Cl2 * lam ^ (2 - p) * hardyQuasiNorm n p f ^ p) ^ (1 / 2 : ℝ) =
        Cl2 ^ (1 / 2 : ℝ) * lam ^ (1 - p / 2) * hardyQuasiNorm n p f ^ (p / 2) := by
      have he1 : (2 - p) * (1 / 2 : ℝ) = 1 - p / 2 := by ring
      have he2 : p * (1 / 2 : ℝ) = p / 2 := by ring
      rw [Real.mul_rpow (by positivity) hfn,
        Real.mul_rpow hCl2.le (by positivity),
        ← Real.rpow_mul hlam.le, ← Real.rpow_mul hnn_f, he1, he2]
    calc eLpNorm g₀ 2 μ
        ≤ (∫⁻ x, radialMaximalFn n g x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := hg₀_norm
      _ ≤ (ENNReal.ofReal (Cl2 * lam ^ (2 - p) * hardyQuasiNorm n p f ^ p)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow (hCl2_bnd hf hlam W) (by positivity)
      _ = ENNReal.ofReal ((Cl2 * lam ^ (2 - p) * hardyQuasiNorm n p f ^ p) ^ (1 / 2 : ℝ)) :=
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)
      _ = ENNReal.ofReal (Cl2 ^ (1 / 2 : ℝ) * lam ^ (1 - p / 2) *
            hardyQuasiNorm n p f ^ (p / 2)) := by rw [halg]
      _ ≤ ENNReal.ofReal (C * lam ^ (1 - p / 2) * hardyQuasiNorm n p f ^ (p / 2)) := by
          gcongr; exact le_max_left _ _
  obtain ⟨r, hr, hr0, hconv_ae, _⟩ :=
    exists_seq_distConv_tendsto_ae_of_l2 hg₀_mem hg₀_mem hg₀_rep hg₀_rep
  have htail_ae : ∀ᵐ x ∂μ, whitneyTailSum n s W x < ⊤ :=
    ae_lt_top (measurable_whitneyTailSum n s W)
      ((hCt1_bnd W).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hΩ)).ne
  refine ⟨g₀, hg₀_mem, hg₀_norm', hg₀_rep, ?_, ?_⟩
  · filter_upwards [hconv_ae] with x hconv hx
    exact tendsto_nhds_unique hconv
      (tendsto_distConv_czGoodDist_on_open n s N hlam W hΩ hr hr0 hx)
  · filter_upwards [hconv_ae, htail_ae] with x hconv htail hx
    have hb0 := tendsto_distConv_czBadSum_zero_of_notMem n s N hlam W hΩ hr hr0 hx htail
    have hf_lim :
        Tendsto (fun m ↦ distConv f (koranyiMollifier n) (hr m) x) atTop (𝓝 (g₀ x)) := by
      have hadd := hconv.add hb0
      rw [add_zero] at hadd
      refine hadd.congr fun m ↦ ?_
      rw [distConv_def, distConv_def, distConv_def, czGoodDist_apply, sub_add_cancel]
    have hnorm_lim : Tendsto (fun m ↦ ‖distConv f (koranyiMollifier n) (hr m) x‖)
        atTop (𝓝 ‖g₀ x‖) := continuous_norm.continuousAt.tendsto.comp hf_lim
    have hM_le : grandMaximalFn n N f x ≤ ENNReal.ofReal lam :=
      not_lt.mp (mem_grandLevelSet_iff.not.mp hx)
    have hbound :
        ∀ m : ℕ, ‖distConv f (koranyiMollifier n) (hr m) x‖ ≤ C * lam := fun m ↦ by
      have he : ‖distConv f (koranyiMollifier n) (hr m) x‖ₑ ≤ ENNReal.ofReal (C * lam) := by
        calc ‖distConv f (koranyiMollifier n) (hr m) x‖ₑ
            ≤ radialMaximalFn n f x :=
              enorm_distConv_koranyiMollifier_le_radialMaximalFn f (hr m) x
          _ ≤ ENNReal.ofReal Crad * grandMaximalFn n N f x := hCrad_bnd f x
          _ ≤ ENNReal.ofReal C * ENNReal.ofReal lam := by gcongr; exact le_max_right _ _
          _ = ENNReal.ofReal (C * lam) := (ENNReal.ofReal_mul hC_pos.le).symm
      rw [← ofReal_norm] at he
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp he
    exact le_of_tendsto hnorm_lim (Filter.Eventually.of_forall hbound)

/-- **Nested agreement of good functions**: for $0 < \lambda_1 \le \lambda_2$, any $L^2$
representatives $g_1, g_2$ of $g_{\lambda_1}, g_{\lambda_2}$ agree a.e. on
$\Omega_{\lambda_1}^c$. -/
theorem czGoodFun_ae_eq_on_compl (n s N : ℕ) {f : TemperedDist n}
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hlam₁₂ : lam₁ ≤ lam₂)
    (W₁ : WhitneyCover n (grandLevelSet n N f lam₁))
    (W₂ : WhitneyCover n (grandLevelSet n N f lam₂))
    (hΩ₁ : HomogeneousGroup.haarMeasure (CRHeisenberg n) (grandLevelSet n N f lam₁) < ⊤)
    (hΩ₂ : HomogeneousGroup.haarMeasure (CRHeisenberg n) (grandLevelSet n N f lam₂) < ⊤)
    {g₁ g₂ : CRHeisenberg n → ℂ}
    (hg₁ : MemLp g₁ 2 (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    (hg₂ : MemLp g₂ 2 (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    (hrep₁ : ∀ ψ : SchwartzSpace n,
      czGoodDist n s N hlam₁ W₁ hΩ₁ ψ =
        ∫ x : CRHeisenberg n, g₁ x * schwartzEval ψ x
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n))
    (hrep₂ : ∀ ψ : SchwartzSpace n,
      czGoodDist n s N hlam₂ W₂ hΩ₂ ψ =
        ∫ x : CRHeisenberg n, g₂ x * schwartzEval ψ x
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) :
    ∀ᵐ x ∂HomogeneousGroup.haarMeasure (CRHeisenberg n),
      x ∉ grandLevelSet n N f lam₁ → g₂ x = g₁ x := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  obtain ⟨Ct1, _, hCt1_bnd⟩ := lintegral_whitneyTailSum_le n s
  obtain ⟨r, hr, hr0, hconv₁, hconv₂⟩ :=
    exists_seq_distConv_tendsto_ae_of_l2 hg₁ hg₂ hrep₁ hrep₂
  have htail₁ : ∀ᵐ x ∂μ, whitneyTailSum n s W₁ x < ⊤ :=
    ae_lt_top (measurable_whitneyTailSum n s W₁)
      ((hCt1_bnd W₁).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hΩ₁)).ne
  have htail₂ : ∀ᵐ x ∂μ, whitneyTailSum n s W₂ x < ⊤ :=
    ae_lt_top (measurable_whitneyTailSum n s W₂)
      ((hCt1_bnd W₂).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hΩ₂)).ne
  filter_upwards [hconv₁, hconv₂, htail₁, htail₂] with x h1 h2 ht1 ht2 hx1
  have hx2 : x ∉ grandLevelSet n N f lam₂ :=
    fun hmem ↦ hx1 (grandLevelSet_antitone f hlam₁₂ hmem)
  have hb1 := tendsto_distConv_czBadSum_zero_of_notMem n s N hlam₁ W₁ hΩ₁ hr hr0 hx1 ht1
  have hb2 := tendsto_distConv_czBadSum_zero_of_notMem n s N hlam₂ W₂ hΩ₂ hr hr0 hx2 ht2
  have hdiff_lim :
      Tendsto (fun m ↦ distConv (czGoodDist n s N hlam₂ W₂ hΩ₂) (koranyiMollifier n)
      (hr m) x - distConv (czGoodDist n s N hlam₁ W₁ hΩ₁) (koranyiMollifier n) (hr m) x)
      atTop (𝓝 (g₂ x - g₁ x)) := h2.sub h1
  have hdiff_zero :
      Tendsto (fun m ↦ distConv (czGoodDist n s N hlam₂ W₂ hΩ₂) (koranyiMollifier n)
      (hr m) x - distConv (czGoodDist n s N hlam₁ W₁ hΩ₁) (koranyiMollifier n) (hr m) x)
      atTop (𝓝 0) := by
    have hsub := hb1.sub hb2
    rw [sub_zero] at hsub
    refine hsub.congr fun m ↦ ?_
    rw [distConv_def, distConv_def, distConv_def, distConv_def, czGoodDist_apply, czGoodDist_apply]
    ring
  exact sub_eq_zero.mp (tendsto_nhds_unique hdiff_lim hdiff_zero)

end GoodFunAE

/-! ### 5. Dyadic Distributional Limits as $k \to -\infty$ and $k \to +\infty$ -/

section DistributionalLimits

private lemma memLp_two_schwartzEval {n : ℕ} (φ : SchwartzSpace n) :
    MemLp (schwartzEval φ) 2 (HomogeneousGroup.haarMeasure (CRHeisenberg n)) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let M : ℝ := SchwartzMap.seminorm ℂ 0 0 φ
  have hM : 0 ≤ M := apply_nonneg _ _
  have hint_sq : Integrable (fun x : CRHeisenberg n ↦ ‖schwartzEval φ x‖ ^ 2) μ := by
    refine ((integrable_schwartzEval φ).norm.const_mul M).mono'
      ((continuous_schwartzEval φ).norm.pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (norm_schwartzEval_le_seminorm φ x) (norm_nonneg _)
  exact (memLp_two_iff_integrable_sq_norm (continuous_schwartzEval φ).aestronglyMeasurable).mpr
    hint_sq

private lemma tendsto_two_zpow_atTop :
    Tendsto (fun k : ℤ ↦ (2 : ℝ) ^ k) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hN⟩ := exists_nat_gt b
  refine ⟨(N : ℤ), fun k hk ↦ ?_⟩
  have hk_nn : 0 ≤ k := le_trans (Nat.cast_nonneg N) hk
  have hk_eq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk_nn
  have hNk : N ≤ k.toNat := by omega
  have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ k.toNat := by
    conv_lhs => rw [← hk_eq, zpow_natCast]
  rw [hpow]
  have hlt : (k.toNat : ℝ) < (2 : ℝ) ^ k.toNat := by
    exact_mod_cast Nat.lt_two_pow_self (n := k.toNat)
  have hle : (N : ℝ) ≤ (k.toNat : ℝ) := Nat.cast_le.mpr hNk
  linarith

/-- **Low-height distributional limit**: for $f \in H^p(\mathbb{H}^n)$ ($0 < p \le 1$) and any
dyadic family of Whitney covers $W_k$ of $\Omega_{2^k}$, $g_{2^k}(\varphi) \to 0$ as
$k \to -\infty$. -/
theorem tendsto_czGoodDist_atBot (n s : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {f : TemperedDist n} (hf : MemHardySpace n p f)
    (W : ∀ k : ℤ, WhitneyCover n (grandLevelSet n (hardySchwartzOrder n p) f ((2 : ℝ) ^ k)))
    (φ : SchwartzSpace n) :
    Tendsto (fun k : ℤ ↦
        czGoodDist n s (hardySchwartzOrder n p) (zpow_pos two_pos k) (W k)
          (measure_grandLevelSet_lt_top hf (zpow_pos two_pos k)) φ)
      atBot (𝓝 0) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  obtain ⟨C, hC, hC_fun⟩ := exists_czGoodFun n s hp0 hp1
  have hφ2 : MemLp (schwartzEval φ) 2 μ := memLp_two_schwartzEval φ
  let Kφ : ℝ := (eLpNorm (schwartzEval φ) 2 μ).toReal
  have hKφ_nn : 0 ≤ Kφ := ENNReal.toReal_nonneg
  let A : ℝ := C * hardyQuasiNorm n p f ^ (p / 2) * Kφ
  have hA_nn : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg (hardyQuasiNorm_nonneg n p f) _)) hKφ_nn
  have hbound : ∀ k : ℤ,
      ‖czGoodDist n s (hardySchwartzOrder n p) (zpow_pos two_pos k) (W k)
          (measure_grandLevelSet_lt_top hf (zpow_pos two_pos k)) φ‖ ≤
        A * ((2 : ℝ) ^ k) ^ (1 - p / 2) := fun k ↦ by
    obtain ⟨g₀, hg₀_mem, hg₀_norm, hg₀_rep, _, _⟩ :=
      hC_fun hf (zpow_pos two_pos k) (W k)
    rw [hg₀_rep φ]
    have hcs_e : ‖∫ x : CRHeisenberg n, g₀ x * schwartzEval φ x ∂μ‖ₑ ≤
        eLpNorm g₀ 2 μ * eLpNorm (schwartzEval φ) 2 μ := by
      calc ‖∫ x : CRHeisenberg n, g₀ x * schwartzEval φ x ∂μ‖ₑ
          ≤ ∫⁻ x : CRHeisenberg n, ‖g₀ x * schwartzEval φ x‖ₑ ∂μ :=
            eNorm_integral_le_lintegral_eNorm _
        _ = ∫⁻ x : CRHeisenberg n, ‖g₀ x‖ₑ * ‖schwartzEval φ x‖ₑ ∂μ := by
            simp_rw [eNorm_mul]
        _ ≤ (∫⁻ x, ‖g₀ x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
              (∫⁻ x, ‖schwartzEval φ x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) :=
            ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
              hg₀_mem.aestronglyMeasurable.eNorm hφ2.aestronglyMeasurable.eNorm
        _ = eLpNorm g₀ 2 μ * eLpNorm (schwartzEval φ) 2 μ := by
            rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
                hg₀_mem.aestronglyMeasurable,
              eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
                hφ2.aestronglyMeasurable]
            simp only [ENNReal.toReal_ofNat, one_div]; rfl
    have hle_e : ‖∫ x : CRHeisenberg n, g₀ x * schwartzEval φ x ∂μ‖ₑ ≤
        ENNReal.ofReal (A * ((2 : ℝ) ^ k) ^ (1 - p / 2)) := by
      calc ‖∫ x : CRHeisenberg n, g₀ x * schwartzEval φ x ∂μ‖ₑ
          ≤ eLpNorm g₀ 2 μ * eLpNorm (schwartzEval φ) 2 μ := hcs_e
        _ ≤ ENNReal.ofReal (C * ((2 : ℝ) ^ k) ^ (1 - p / 2) * hardyQuasiNorm n p f ^ (p / 2)) *
              ENNReal.ofReal Kφ := by
            rw [ENNReal.ofReal_toReal hφ2.eLpNorm_ne_top]
            gcongr
        _ = ENNReal.ofReal (A * ((2 : ℝ) ^ k) ^ (1 - p / 2)) := by
            rw [← ENNReal.ofReal_mul (by
              exact mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg (zpow_pos two_pos k).le _))
                (Real.rpow_nonneg (hardyQuasiNorm_nonneg n p f) _))]
            congr 1; dsimp [A]; ring
    rw [← ofReal_norm] at hle_e
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA_nn
      (Real.rpow_nonneg (zpow_pos two_pos k).le _))).mp hle_e
  have hexp_pos : 0 < 1 - p / 2 := by linarith
  have h2pow_zero : Tendsto (fun k : ℤ ↦ ((2 : ℝ) ^ k) ^ (1 - p / 2)) atBot (𝓝 0) := by
    have h1 : Tendsto (fun k : ℤ ↦ (2 : ℝ) ^ k) atBot (𝓝 0) := by
      have hneg : Tendsto (fun k : ℤ ↦ -k) atBot atTop := tendsto_neg_atBot_atTop
      have hinv : Tendsto (fun m : ℤ ↦ ((2 : ℝ) ^ m)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_two_zpow_atTop
      have hcomp := hinv.comp hneg
      refine hcomp.congr fun k ↦ ?_
      simp [zpow_neg]
    have h2 : ContinuousAt (fun t : ℝ ↦ t ^ (1 - p / 2)) 0 :=
      (Real.continuous_rpow_const hexp_pos.le).continuousAt
    have h0 : (0 : ℝ) ^ (1 - p / 2) = 0 := Real.zero_rpow hexp_pos.ne'
    have hcomp := h2.tendsto.comp h1
    simpa [Function.comp_def, h0] using hcomp
  have hrhs_zero : Tendsto (fun k : ℤ ↦ A * ((2 : ℝ) ^ k) ^ (1 - p / 2)) atBot (𝓝 0) := by
    simpa using h2pow_zero.const_mul A
  refine squeeze_zero_norm' (Filter.Eventually.of_forall hbound) hrhs_zero

/-- **High-height distributional limit**: for $f \in H^p(\mathbb{H}^n)$ ($0 < p \le 1$),
$s \ge \lfloor Q(1/p - 1) \rfloor$, and any dyadic family of Whitney covers $W_k$ of
$\Omega_{2^k}$, $b_{2^k}(\varphi) \to 0$ as $k \to +\infty$. -/
theorem tendsto_czBadSum_atTop (n s : ℕ) {p : ℝ} (hp0 : 0 < p)
    (hs : Int.floor ((homogDim n : ℝ) * (1 / p - 1)) ≤ (s : ℤ))
    {f : TemperedDist n} (hf : MemHardySpace n p f)
    (W : ∀ k : ℤ, WhitneyCover n (grandLevelSet n (hardySchwartzOrder n p) f ((2 : ℝ) ^ k)))
    (φ : SchwartzSpace n) :
    Tendsto (fun k : ℤ ↦
        czBadSum n s (hardySchwartzOrder n p) (zpow_pos two_pos k) (W k)
          (measure_grandLevelSet_lt_top hf (zpow_pos two_pos k)) φ)
      atTop (𝓝 0) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let N := hardySchwartzOrder n p
  let Q : ℕ := homogDim n
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by dsimp [Q]; rw [homogDim]; positivity
  obtain ⟨Ctay, hCtay, hCtay_bnd⟩ := exists_norm_czBadPiece_le_radius_pow_taylor n s N
  let vol1 : ℝ := (μ (Metric.ball (1 : CRHeisenberg n) 1)).toReal
  have h1pos : 0 < μ (Metric.ball (1 : CRHeisenberg n) 1) :=
    Metric.isOpen_ball.measure_pos _ ⟨1, Metric.mem_ball_self zero_lt_one⟩
  have h1top : μ (Metric.ball (1 : CRHeisenberg n) 1) < ⊤ :=
    (measure_mono Metric.ball_subset_closedBall).trans_lt
      (haarMeasure_closedBall_one_pos_and_ne_top n).2.lt_top
  have hvol1_pos : 0 < vol1 := ENNReal.toReal_pos h1pos.ne' h1top.ne
  let M₀ : ℕ := N + s + 1
  let Sφ : ℝ := (Finset.Iic (2 * M₀, 2 * M₀)).sup
    (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin (2 * n + 1))) ℂ) φ
  have hSφ_nn : 0 ≤ Sφ := apply_nonneg _ _
  let K : ℝ := ((4 : ℝ) ^ Q / vol1) * hardyQuasiNorm n p f ^ p
  have hK_nn : 0 ≤ K := by
    dsimp [K]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (hardyQuasiNorm_nonneg n p f) _)
  -- Exponent `α := 1 - p * (Q + s + 1) / Q < 0`
  let α : ℝ := 1 - p * ((Q + s + 1 : ℕ) : ℝ) / (Q : ℝ)
  have hα_neg : α < 0 := by
    have hfl : (Q : ℝ) * (1 / p - 1) < (s : ℝ) + 1 := by
      have h1 := Int.lt_floor_add_one ((Q : ℝ) * (1 / p - 1))
      have h2 : ((Int.floor ((Q : ℝ) * (1 / p - 1)) : ℤ) : ℝ) ≤ (s : ℝ) := by
        exact_mod_cast hs
      linarith
    have hQp : (Q : ℝ) < p * ((Q + s + 1 : ℕ) : ℝ) := by
      have hcast : ((Q + s + 1 : ℕ) : ℝ) = (Q : ℝ) + (s : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hmul := mul_lt_mul_of_pos_left hfl hp0
      have hsimp : p * ((Q : ℝ) * (1 / p - 1)) = (Q : ℝ) - p * (Q : ℝ) := by
        field_simp [hp0.ne']
      linarith
    dsimp [α]
    rw [sub_lt_zero, one_lt_div hQ_pos]
    exact hQp
  -- Eventually `((4^Q / vol1) * (‖f‖^p / (2^k)^p)) ^ (1/Q) ≤ 1 / 2`
  have hlam_top : Tendsto (fun k : ℤ ↦ (2 : ℝ) ^ k) atTop atTop :=
    tendsto_two_zpow_atTop
  have hdiv_zero : Tendsto (fun k : ℤ ↦ K / ((2 : ℝ) ^ k) ^ p) atTop (𝓝 0) := by
    have hp_top : Tendsto (fun k : ℤ ↦ ((2 : ℝ) ^ k) ^ p) atTop atTop :=
      (tendsto_rpow_atTop hp0).comp hlam_top
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hp_top).const_mul K
  have hR_zero :
      Tendsto (fun k : ℤ ↦ (K / ((2 : ℝ) ^ k) ^ p) ^ (1 / (Q : ℝ))) atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (1 / (Q : ℝ))) 0 :=
      (Real.continuous_rpow_const (by positivity)).continuousAt
    have h0 : (0 : ℝ) ^ (1 / (Q : ℝ)) = 0 := Real.zero_rpow (by positivity)
    have hcomp := hcont.tendsto.comp hdiv_zero
    rw [h0] at hcomp
    exact hcomp
  have hevt_half : ∀ᶠ k : ℤ in atTop,
      (K / ((2 : ℝ) ^ k) ^ p) ^ (1 / (Q : ℝ)) ≤ 1 / 2 :=
    hR_zero.eventually (Iic_mem_nhds (by norm_num))
  let B : ℝ := Ctay * K ^ (((Q + s + 1 : ℕ) : ℝ) / (Q : ℝ)) * Sφ
  have hbound_evt : ∀ᶠ k : ℤ in atTop,
      ‖czBadSum n s N (zpow_pos two_pos k) (W k)
          (measure_grandLevelSet_lt_top hf (zpow_pos two_pos k)) φ‖ ≤
        B * ((2 : ℝ) ^ k) ^ α := by
    filter_upwards [hevt_half] with k hk
    let lam : ℝ := (2 : ℝ) ^ k
    have hlam : 0 < lam := zpow_pos two_pos k
    let hΩ := measure_grandLevelSet_lt_top hf hlam
    let Rk : ℝ := (K / lam ^ p) ^ (1 / (Q : ℝ))
    have hRk_nn : 0 ≤ Rk := Real.rpow_nonneg (div_nonneg hK_nn (by positivity)) _
    have hμ_le : (μ (grandLevelSet n N f lam)).toReal ≤ hardyQuasiNorm n p f ^ p / lam ^ p := by
      have h1 := measure_grandLevelSet_le hf hlam
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rwa [ENNReal.toReal_ofReal (div_nonneg (Real.rpow_nonneg (hardyQuasiNorm_nonneg n p f) _)
        (by positivity))] at h2
    have hvol_sum_le :
        ((4 : ℝ) ^ Q / vol1) * (μ (grandLevelSet n N f lam)).toReal ≤ K / lam ^ p := by
      dsimp [K]
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hμ_le (by positivity)
    have hrad_le : ∀ i : (W k).idx, (W k).radius i ≤ Rk := fun i ↦ by
      refine (radius_le_of_measure_lt_top (W k) hΩ i).trans ?_
      exact Real.rpow_le_rpow (mul_nonneg (by positivity) ENNReal.toReal_nonneg) hvol_sum_le
        (by positivity)
    have hsumm_norm := summable_norm_czBadPiece n s N hlam (W k) hΩ φ
    obtain ⟨hsumm_r, htsum_r⟩ := summable_radius_pow_of_measure_lt_top (W k) hΩ
    have hpt : ∀ i : (W k).idx, ‖czBadPiece n s (W k) f i φ‖ ≤
        (Ctay * lam * Rk ^ (s + 1) * Sφ) * ((W k).radius i) ^ Q := fun i ↦ by
      have hri_half : (W k).radius i ≤ 1 / 2 := (hrad_le i).trans hk
      have h1 := hCtay_bnd hlam (W k) i hri_half φ
      have hpow_split : ((W k).radius i) ^ (Q + s + 1) =
          ((W k).radius i) ^ Q * ((W k).radius i) ^ (s + 1) := by
        rw [← pow_add]; congr 1
      have hpow_le : ((W k).radius i) ^ (s + 1) ≤ Rk ^ (s + 1) :=
        pow_le_pow_left₀ ((W k).radius_pos i).le (hrad_le i) _
      calc ‖czBadPiece n s (W k) f i φ‖
          ≤ Ctay * lam * ((W k).radius i) ^ (Q + s + 1) * Sφ := h1
        _ = Ctay * lam * (((W k).radius i) ^ Q * ((W k).radius i) ^ (s + 1)) * Sφ := by
            rw [hpow_split]
        _ ≤ Ctay * lam * (((W k).radius i) ^ Q * Rk ^ (s + 1)) * Sφ := by
            have hri_nn : 0 ≤ (W k).radius i := ((W k).radius_pos i).le
            gcongr
        _ = (Ctay * lam * Rk ^ (s + 1) * Sφ) * ((W k).radius i) ^ Q := by ring
    have hRk_pow : Rk ^ (s + 1) * (K / lam ^ p) =
        K ^ (((Q + s + 1 : ℕ) : ℝ) / (Q : ℝ)) *
          lam ^ (-p * ((Q + s + 1 : ℕ) : ℝ) / (Q : ℝ)) := by
      have h1 : Rk ^ (s + 1) * (K / lam ^ p) =
          (K / lam ^ p) ^ (((Q + s + 1 : ℕ) : ℝ) / (Q : ℝ)) := by
        rw [← Real.rpow_natCast Rk (s + 1)]
        dsimp [Rk]
        rw [← Real.rpow_mul (div_nonneg hK_nn (by positivity))]
        conv_lhs => rhs; rw [← Real.rpow_one (K / lam ^ p)]
        by_cases hK0 : K / lam ^ p = 0
        · rw [hK0, Real.zero_rpow (by positivity), zero_mul, Real.zero_rpow (by positivity)]
        · rw [← Real.rpow_add (lt_of_le_of_ne (div_nonneg hK_nn (by positivity)) (Ne.symm hK0))]
          congr 1; push_cast; field_simp [hQ_pos.ne']; ring
      rw [h1, Real.div_rpow hK_nn (by positivity), div_eq_mul_inv,
        ← Real.rpow_mul hlam.le, ← Real.rpow_neg hlam.le]
      congr 2; ring
    rw [czBadSum_apply]
    calc ‖∑' i : (W k).idx, czBadPiece n s (W k) f i φ‖
        ≤ ∑' i : (W k).idx, ‖czBadPiece n s (W k) f i φ‖ :=
          norm_tsum_le_tsum_norm hsumm_norm
      _ ≤ ∑' i : (W k).idx, (Ctay * lam * Rk ^ (s + 1) * Sφ) * ((W k).radius i) ^ Q :=
          hsumm_norm.tsum_le_tsum hpt (hsumm_r.mul_left _)
      _ = (Ctay * lam * Rk ^ (s + 1) * Sφ) *
            ∑' i : (W k).idx, ((W k).radius i) ^ Q := tsum_mul_left
      _ ≤ (Ctay * lam * Rk ^ (s + 1) * Sφ) * (K / lam ^ p) :=
          mul_le_mul_of_nonneg_left (htsum_r.trans hvol_sum_le) (by positivity)
      _ = Ctay * lam * (Rk ^ (s + 1) * (K / lam ^ p)) * Sφ := by ring
      _ = Ctay * lam *
            (K ^ (((Q + s + 1 : ℕ) : ℝ) / (Q : ℝ)) *
              lam ^ (-p * ((Q + s + 1 : ℕ) : ℝ) / (Q : ℝ))) * Sφ := by rw [hRk_pow]
      _ = B * (lam ^ (1 : ℝ) * lam ^ (-p * ((Q + s + 1 : ℕ) : ℝ) / (Q : ℝ))) := by
          rw [Real.rpow_one]; dsimp [B]; ring
      _ = B * lam ^ α := by
          rw [← Real.rpow_add hlam]; congr 2; dsimp [α]; ring
  have hlamα_zero : Tendsto (fun k : ℤ ↦ ((2 : ℝ) ^ k) ^ α) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (neg_pos.mpr hα_neg)).comp hlam_top
    simpa [Function.comp_def, neg_neg] using h
  have hrhs_zero : Tendsto (fun k : ℤ ↦ B * ((2 : ℝ) ^ k) ^ α) atTop (𝓝 0) := by
    simpa using hlamα_zero.const_mul B
  exact squeeze_zero_norm' hbound_evt hrhs_zero

end DistributionalLimits

end PaperLib.CRHeisenberg

