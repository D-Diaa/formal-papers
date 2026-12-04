module

public import PaperLib.Probability.SingularSPDE.KpzColeHopf.SheChaosTime
import PaperLib.Probability.SingularSPDE.KpzColeHopf.RenormFactor
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Multi-Time Feynman–Kac Weak Convergence

This module establishes the uniform-in-$x$ multi-time weak convergence of the renormalized
Feynman–Kac weight needed for strong $L^2(\Delta_n)$ convergence of the approximating SHE chaos
kernels:

* `continuous_integral_brownian_prod`: continuity in the starting point $x \in \mathbb{T}^1$ of
  the unrenormalized multi-time Brownian expectation.
* `tendsto_integral_prod_mul_renormFactor_uniform`: uniform-in-$x$ multi-time weak convergence of
  $\mathbb{E}_B[w_0(X_t)\,\Phi_\varepsilon(t, B) \prod_{k=0}^{m-1} f_k(X_{u_k})]$ as
  $\varepsilon \downarrow 0$, proved by induction on $m$ using
  `renormFactor_eq_mul_mul_exp_crossQuad` and `abs_crossQuad_le_eps_and_sqrt`.
-/

open MeasureTheory Filter Set Topology ProbabilityTheory
open scoped ENNReal NNReal ContDiff

namespace ProbabilityTheory.KpzColeHopf

section MultiTimeUniformLimit

/-- Helper: every continuous function on $\mathbb{T}^1$ admits a finite $\alpha$-net for uniform
translation perturbations on $\mathbb{T}^1$. -/
private lemma exists_finset_torus_net {w₀ : UnitAddTorus (Fin 1) → ℝ} (hw₀ : Continuous w₀)
    {α : ℝ} (hα : 0 < α) :
    ∃ S : Finset (UnitAddTorus (Fin 1)),
      ∀ x : UnitAddTorus (Fin 1), ∃ y ∈ S,
        ∀ z : UnitAddTorus (Fin 1), |w₀ (x + z) - w₀ (y + z)| < α := by
  have hU_ex : ∀ y : UnitAddTorus (Fin 1),
      ∃ U : Set (UnitAddTorus (Fin 1)), IsOpen U ∧ y ∈ U ∧
        ∀ x ∈ U, ∀ z : UnitAddTorus (Fin 1), |w₀ (x + z) - w₀ (y + z)| < α := fun y ↦ by
    let O : Set (UnitAddTorus (Fin 1) × UnitAddTorus (Fin 1)) :=
      {p | |w₀ (p.1 + p.2) - w₀ (y + p.2)| < α}
    have hO_open : IsOpen O :=
      isOpen_lt (((hw₀.comp (continuous_fst.add continuous_snd)).sub
        (hw₀.comp (continuous_const.add continuous_snd))).abs) continuous_const
    have hsub : ({y} : Set (UnitAddTorus (Fin 1))) ×ˢ (univ : Set (UnitAddTorus (Fin 1))) ⊆ O := by
      intro p hp
      rcases hp with ⟨rfl, _⟩
      change |w₀ (p.1 + p.2) - w₀ (p.1 + p.2)| < α
      simpa only [sub_self, abs_zero] using hα
    obtain ⟨U, V, hU_open, _, hyU, hV_univ, hUV⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ hO_open hsub
    refine ⟨U, hU_open, hyU (mem_singleton y),
      fun x hx z ↦ hUV (mk_mem_prod hx (hV_univ (mem_univ z)))⟩
  choose U hU_open hyU hU_bd using hU_ex
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover U hU_open
    fun x _ ↦ mem_iUnion.mpr ⟨x, hyU x⟩
  refine ⟨S, fun x ↦ ?_⟩
  rcases mem_iUnion₂.mp (hS (mem_univ x)) with ⟨y, hyS, hxy⟩
  exact ⟨y, hyS, hU_bd y x hxy⟩

/-- Uniform-in-$x$ weak convergence of the single-time renormalized Feynman–Kac expectation
$\mathbb{E}_B[w_0(x + \sqrt{2} B_t)\,\Phi_\varepsilon(t, B)] \to (P_t w_0)(x)$ as
$\varepsilon \downarrow 0$. -/
private lemma tendsto_integral_continuous_mul_renormFactor_uniform {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsSpatiallyEvenMollifier 1 ρ) {t : ℝ} (ht : 0 ≤ t)
    {w₀ : UnitAddTorus (Fin 1) → ℝ} (hw₀ : Continuous w₀) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x : UnitAddTorus (Fin 1),
      |∫ om, w₀ (torusBM x t om) * renormFactor ρ ε t (gluedWienerPath om) ∂stdWienerInfinitePi -
        torusHeatFlow1D w₀ t x| ≤ η := by
  obtain ⟨C₁, hC₁, hL1⟩ := exists_uniform_Lp_renormFactor hρ.1 ht 1
  let α : ℝ := η / (C₁ + 2)
  have hα : 0 < α := by dsimp only [α]; positivity
  obtain ⟨S, hS⟩ := exists_finset_torus_net hw₀ hα
  have hpt : ∀ y ∈ S, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |∫ om, w₀ (torusBM y t om) * renormFactor ρ ε t (gluedWienerPath om) ∂stdWienerInfinitePi -
        torusHeatFlow1D w₀ t y| < α := fun y _ ↦
    (Metric.tendsto_nhds.mp (tendsto_integral_continuous_mul_renormFactor hρ ht hw₀ y)) α hα
  have hS_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y ∈ S,
      |∫ om, w₀ (torusBM y t om) * renormFactor ρ ε t (gluedWienerPath om) ∂stdWienerInfinitePi -
        torusHeatFlow1D w₀ t y| < α :=
    (Filter.eventually_all_finset S).mpr hpt
  have hIoc_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc (0 : ℝ) 1 :=
    Ioc_mem_nhdsGT zero_lt_one
  filter_upwards [hS_ev, hIoc_ev] with ε hεS hεIoc x
  obtain ⟨y, hyS, hxy⟩ := hS x
  obtain ⟨Mw, hMw⟩ := isCompact_univ.exists_bound_of_continuousOn hw₀.continuousOn
  obtain ⟨Er, hEr_nn, hEr⟩ := exists_bound_renormFactor hρ.1 ε ht
  have hphi_c := continuous_renormFactor hρ.1 ε ht
  have hint_phi : Integrable (fun om ↦ renormFactor ρ ε t (gluedWienerPath om))
      stdWienerInfinitePi :=
    Integrable.of_bound (hphi_c.measurable.comp measurable_gluedWienerPath).aestronglyMeasurable
      Er (.of_forall fun om ↦ by
        have hp : 0 < renormFactor ρ ε t (gluedWienerPath om) := by
          rw [renormFactor_apply]; exact Real.exp_pos _
        rw [Real.norm_of_nonneg hp.le]; exact hEr _)
  have hint_w : ∀ u : UnitAddTorus (Fin 1), Integrable
      (fun om ↦ w₀ (torusBM u t om) * renormFactor ρ ε t (gluedWienerPath om))
      stdWienerInfinitePi := fun u ↦
    Integrable.of_bound
      ((hw₀.measurable.comp (measurable_torusBM u t)).mul
        (hphi_c.measurable.comp measurable_gluedWienerPath)).aestronglyMeasurable
      (max 0 Mw * Er) (.of_forall fun om ↦ by
        have hp : 0 < renormFactor ρ ε t (gluedWienerPath om) := by
          rw [renormFactor_apply]; exact Real.exp_pos _
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp]
        exact mul_le_mul ((Real.norm_eq_abs _ ▸ hMw _ (mem_univ _)).trans (le_max_right 0 Mw))
          (hEr _) hp.le (le_max_left 0 Mw))
  have h1 : |∫ om, w₀ (torusBM x t om) * renormFactor ρ ε t (gluedWienerPath om)
        ∂stdWienerInfinitePi -
      ∫ om, w₀ (torusBM y t om) * renormFactor ρ ε t (gluedWienerPath om)
        ∂stdWienerInfinitePi| ≤ α * C₁ := by
    rw [← integral_sub (hint_w x) (hint_w y)]
    refine (abs_integral_le_integral_abs).trans ?_
    have hpt_bd : ∀ om, |w₀ (torusBM x t om) * renormFactor ρ ε t (gluedWienerPath om) -
        w₀ (torusBM y t om) * renormFactor ρ ε t (gluedWienerPath om)| ≤
        α * renormFactor ρ ε t (gluedWienerPath om) := fun om ↦ by
      have hp : 0 < renormFactor ρ ε t (gluedWienerPath om) := by
        rw [renormFactor_apply]; exact Real.exp_pos _
      rw [← sub_mul, abs_mul, abs_of_pos hp]
      have hbm_x : torusBM x t om = x + torusBM 0 t om := by
        simp only [torusBM_apply, zero_add]
      have hbm_y : torusBM y t om = y + torusBM 0 t om := by
        simp only [torusBM_apply, zero_add]
      rw [hbm_x, hbm_y]
      exact mul_le_mul_of_nonneg_right (hxy _).le hp.le
    calc ∫ om, |w₀ (torusBM x t om) * renormFactor ρ ε t (gluedWienerPath om) -
            w₀ (torusBM y t om) * renormFactor ρ ε t (gluedWienerPath om)| ∂stdWienerInfinitePi
        ≤ ∫ om, α * renormFactor ρ ε t (gluedWienerPath om) ∂stdWienerInfinitePi :=
          integral_mono ((hint_w x).sub (hint_w y)).abs (hint_phi.const_mul α) hpt_bd
      _ = α * ∫ om, renormFactor ρ ε t (gluedWienerPath om) ∂stdWienerInfinitePi :=
          integral_const_mul _ _
      _ ≤ α * C₁ := mul_le_mul_of_nonneg_left
            (by simpa only [pow_one] using (hL1 ε hεIoc t ⟨ht, le_rfl⟩).2) hα.le
  have h2 : |torusHeatFlow1D w₀ t x - torusHeatFlow1D w₀ t y| ≤ α := by
    rw [← integral_torusBM_eq_torusHeatFlow1D ht hw₀ x,
      ← integral_torusBM_eq_torusHeatFlow1D ht hw₀ y]
    have hi0 : ∀ u : UnitAddTorus (Fin 1), Integrable (fun om ↦ w₀ (torusBM u t om))
        stdWienerInfinitePi := fun u ↦
      Integrable.of_bound (hw₀.measurable.comp (measurable_torusBM u t)).aestronglyMeasurable
        (max 0 Mw) (.of_forall fun om ↦ (hMw _ (mem_univ _)).trans (le_max_right 0 Mw))
    rw [← integral_sub (hi0 x) (hi0 y)]
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ om, |w₀ (torusBM x t om) - w₀ (torusBM y t om)| ∂stdWienerInfinitePi
        ≤ ∫ _om, α ∂stdWienerInfinitePi :=
          integral_mono ((hi0 x).sub (hi0 y)).abs (integrable_const α) fun om ↦ by
            simp only [torusBM_apply]
            exact (hxy _).le
      _ = α := by rw [integral_const, probReal_univ, one_smul]
  have h3 := (hεS y hyS).le
  have htri : |∫ om, w₀ (torusBM x t om) * renormFactor ρ ε t (gluedWienerPath om)
        ∂stdWienerInfinitePi - torusHeatFlow1D w₀ t x| ≤
      |∫ om, w₀ (torusBM x t om) * renormFactor ρ ε t (gluedWienerPath om) ∂stdWienerInfinitePi -
        ∫ om, w₀ (torusBM y t om) * renormFactor ρ ε t (gluedWienerPath om) ∂stdWienerInfinitePi| +
      |∫ om, w₀ (torusBM y t om) * renormFactor ρ ε t (gluedWienerPath om) ∂stdWienerInfinitePi -
        torusHeatFlow1D w₀ t y| +
      |torusHeatFlow1D w₀ t y - torusHeatFlow1D w₀ t x| := by
    have ha := abs_sub_le
      (∫ om, w₀ (torusBM x t om) * renormFactor ρ ε t (gluedWienerPath om) ∂stdWienerInfinitePi)
      (∫ om, w₀ (torusBM y t om) * renormFactor ρ ε t (gluedWienerPath om) ∂stdWienerInfinitePi)
      (torusHeatFlow1D w₀ t x)
    have hb := abs_sub_le
      (∫ om, w₀ (torusBM y t om) * renormFactor ρ ε t (gluedWienerPath om) ∂stdWienerInfinitePi)
      (torusHeatFlow1D w₀ t y) (torusHeatFlow1D w₀ t x)
    linarith
  rw [abs_sub_comm (torusHeatFlow1D w₀ t y)] at htri
  have hsum : α * C₁ + α + α = η := by
    dsimp only [α]
    have hpos : C₁ + 2 ≠ 0 := by linarith
    field_simp [hpos]; ring
  linarith

/-- Continuity in the starting point $x \in \mathbb{T}^1$ of the unrenormalized multi-time Brownian
expectation $\mathbb{E}_B[w_0(x + \sqrt{2} B_t) \prod_{k=0}^{m-1} f_k(x + \sqrt{2} B_{u_k})]$. -/
public lemma continuous_integral_brownian_prod {m : ℕ} {t : ℝ} (u : Fin m → ℝ)
    {f : Fin m → UnitAddTorus (Fin 1) → ℝ} (hf : ∀ k, Continuous (f k))
    {w₀ : UnitAddTorus (Fin 1) → ℝ} (hw₀ : Continuous w₀) :
    Continuous fun x : UnitAddTorus (Fin 1) ↦
      ∫ om, w₀ (torusBM x t om) * (∏ k : Fin m, f k (torusBM x (u k) om))
        ∂stdWienerInfinitePi := by
  obtain ⟨Mw, hMw⟩ := isCompact_univ.exists_bound_of_continuousOn hw₀.continuousOn
  have hMf_ex : ∀ k : Fin m, ∃ M : ℝ, 0 ≤ M ∧ ∀ y, |f k y| ≤ M := fun k ↦ by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (hf k).continuousOn
    exact ⟨max 0 M, le_max_left 0 M, fun y ↦ (Real.norm_eq_abs _ ▸ hM y (mem_univ y)).trans
      (le_max_right 0 M)⟩
  choose Mf hMf_nn hMf using hMf_ex
  refine continuous_of_dominated (bound := fun _ ↦ max 0 Mw * ∏ k : Fin m, Mf k) ?_ ?_
    (integrable_const _) (.of_forall fun om ↦ ?_)
  · intro x
    exact ((hw₀.measurable.comp (measurable_torusBM x t)).mul
      (Finset.measurable_prod _ fun k _ ↦
        (hf k).measurable.comp (measurable_torusBM x (u k)))).aestronglyMeasurable
  · intro x
    refine .of_forall fun om ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
    exact mul_le_mul ((Real.norm_eq_abs _ ▸ hMw _ (mem_univ _)).trans (le_max_right 0 Mw))
      (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ hMf k _)
      (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (le_max_left 0 Mw)
  · have hbm_c : ∀ r : ℝ, Continuous fun x : UnitAddTorus (Fin 1) ↦ torusBM x r om := fun r ↦ by
      have heq : (fun x : UnitAddTorus (Fin 1) ↦ torusBM x r om) = fun x ↦ x + torusBM 0 r om :=
        funext fun x ↦ by simp only [torusBM_apply, zero_add]
      rw [heq]; exact continuous_id.add continuous_const
    exact (hw₀.comp (hbm_c t)).mul (continuous_finsetProd _ fun k _ ↦ (hf k).comp (hbm_c (u k)))

/-- **Uniform multi-time weak convergence of the renormalized Feynman–Kac weight**: for any
spatially-even parabolic mollifier $\rho$, $t \ge 0$, monotone evaluation times
$0 \le u_0 \le \dots \le u_{m-1} \le t$, and continuous functions $w_0, f_0, \dots, f_{m-1} \in
C(\mathbb{T}^1, \mathbb{R})$,
$$\sup_{x \in \mathbb{T}^1} \Big|\mathbb{E}_B\Big[w_0(X_t)\,\Phi_\varepsilon(t, B)
  \prod_{k=0}^{m-1} f_k(X_{u_k})\Big] - \mathbb{E}_B\Big[w_0(X_t)
  \prod_{k=0}^{m-1} f_k(X_{u_k})\Big]\Big| \to 0$$
as $\varepsilon \downarrow 0$. -/
public theorem tendsto_integral_prod_mul_renormFactor_uniform {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsSpatiallyEvenMollifier 1 ρ) (m : ℕ) :
    ∀ {t : ℝ}, 0 ≤ t →
      ∀ (u : Fin m → ℝ), (∀ k, u k ∈ Icc (0 : ℝ) t) → Monotone u →
      ∀ (f : Fin m → UnitAddTorus (Fin 1) → ℝ), (∀ k, Continuous (f k)) →
      ∀ {w₀ : UnitAddTorus (Fin 1) → ℝ}, Continuous w₀ →
      ∀ {η : ℝ}, 0 < η →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x : UnitAddTorus (Fin 1),
          |∫ om, w₀ (torusBM x t om) * renormFactor ρ ε t (gluedWienerPath om) *
              (∏ k : Fin m, f k (torusBM x (u k) om)) ∂stdWienerInfinitePi -
            ∫ om, w₀ (torusBM x t om) *
              (∏ k : Fin m, f k (torusBM x (u k) om)) ∂stdWienerInfinitePi| ≤ η := by
  induction m with
  | zero =>
    intro t ht u _ _ f _ w₀ hw₀ η hη
    filter_upwards [tendsto_integral_continuous_mul_renormFactor_uniform hρ ht hw₀ hη] with ε hε x
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    rw [integral_torusBM_eq_torusHeatFlow1D ht hw₀ x]
    exact hε x
  | succ m ih =>
    intro t ht u hu_mem hu_mono f hf w₀ hw₀ η hη
    let s : ℝ := u 0
    have hs : 0 ≤ s := (hu_mem 0).1
    have hst : s ≤ t := (hu_mem 0).2
    let t' : ℝ := t - s
    have ht' : 0 ≤ t' := sub_nonneg.mpr hst
    let u' : Fin m → ℝ := fun k ↦ u k.succ - s
    have hu'_mem : ∀ k, u' k ∈ Icc (0 : ℝ) t' := fun k ↦
      ⟨sub_nonneg.mpr (hu_mono (Fin.zero_le k.succ)),
        sub_le_sub_right (hu_mem k.succ).2 s⟩
    have hu'_mono : Monotone u' := fun a b hab ↦
      sub_le_sub_right (hu_mono (Fin.succ_le_succ_iff.mpr hab)) s
    let f' : Fin m → UnitAddTorus (Fin 1) → ℝ := fun k ↦ f k.succ
    have hf' : ∀ k, Continuous (f' k) := fun k ↦ hf k.succ
    -- Bounds on `w₀`, `f`, `renormFactor`, and `crossQuad`
    obtain ⟨Mw₀, hMw₀⟩ := isCompact_univ.exists_bound_of_continuousOn hw₀.continuousOn
    let Mw : ℝ := max 0 Mw₀
    have hMw_nn : 0 ≤ Mw := le_max_left 0 Mw₀
    have hMw : ∀ y, |w₀ y| ≤ Mw := fun y ↦
      (Real.norm_eq_abs _ ▸ hMw₀ y (mem_univ y)).trans (le_max_right 0 Mw₀)
    have hMf_ex : ∀ k : Fin (m + 1), ∃ M : ℝ, 0 ≤ M ∧ ∀ y, |f k y| ≤ M := fun k ↦ by
      obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (hf k).continuousOn
      exact ⟨max 0 M, le_max_left 0 M, fun y ↦
        (Real.norm_eq_abs _ ▸ hM y (mem_univ y)).trans (le_max_right 0 M)⟩
    choose Mf hMf_nn hMf using hMf_ex
    let Mprod : ℝ := ∏ k : Fin (m + 1), Mf k
    have hMprod_nn : 0 ≤ Mprod := Finset.prod_nonneg fun k _ ↦ hMf_nn k
    obtain ⟨C₁_t, hC₁_t_nn, hL1_t⟩ := exists_uniform_Lp_renormFactor hρ.1 ht 1
    obtain ⟨C₁_s, hC₁_s_nn, hL1_s⟩ := exists_uniform_Lp_renormFactor hρ.1 hs 1
    obtain ⟨R₀, M_K, hR₀, hMK, _, _, hper_bd⟩ := exists_mollCov_support_bound hρ.1
    let Kq : ℝ := (2 * R₀ + 3) * R₀ ^ 2 * M_K
    have hKq_nn : 0 ≤ Kq := by dsimp only [Kq]; positivity
    -- Inner expectations `H_ε(y)` and `H_0(y)` on `[0, t']`
    let H₀ : UnitAddTorus (Fin 1) → ℝ := fun y ↦
      ∫ om₂, w₀ (torusBM y t' om₂) * (∏ k : Fin m, f' k (torusBM y (u' k) om₂))
        ∂stdWienerInfinitePi
    let Hε : ℝ → UnitAddTorus (Fin 1) → ℝ := fun ε y ↦
      ∫ om₂, w₀ (torusBM y t' om₂) * renormFactor ρ ε t' (gluedWienerPath om₂) *
        (∏ k : Fin m, f' k (torusBM y (u' k) om₂)) ∂stdWienerInfinitePi
    have hH₀_c : Continuous H₀ := continuous_integral_brownian_prod u' hf' hw₀
    have hg₀_c : Continuous fun y : UnitAddTorus (Fin 1) ↦ f 0 y * H₀ y := (hf 0).mul hH₀_c
    -- Tolerance split into 3 pieces: cross term, inner IH term, outer `m = 0` term
    have hMf0_nn : 0 ≤ Mf 0 := hMf_nn 0
    let α_in : ℝ := η / (3 * (Mf 0 * C₁_s + 1))
    have hα_in : 0 < α_in := by dsimp only [α_in]; positivity
    have hev_in := ih ht' u' hu'_mem hu'_mono f' hf' hw₀ hα_in
    have hev_out := tendsto_integral_continuous_mul_renormFactor_uniform hρ hs hg₀_c
      (by linarith : 0 < η / 3)
    have hIoc_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
    have hcross_ev' : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        |Mw * Mprod * C₁_t * (Real.exp (Kq * ε) * (Kq * ε))| < η / 3 := by
      have hlim : Tendsto (fun ε : ℝ ↦ Mw * Mprod * C₁_t * (Real.exp (Kq * ε) * (Kq * ε)))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h0 : Mw * Mprod * C₁_t * (Real.exp (Kq * 0) * (Kq * 0)) = 0 := by ring
        have hcont : Continuous fun ε : ℝ ↦
            Mw * Mprod * C₁_t * (Real.exp (Kq * ε) * (Kq * ε)) :=
          continuous_const.mul
            ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
              (continuous_const.mul continuous_id))
        simpa only [h0] using
          (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      filter_upwards [Metric.tendsto_nhds.mp hlim (η / 3) (by linarith)] with ε hε
      simpa only [Real.dist_eq, sub_zero] using hε
    -- Helper: Brownian motion splitting `torusBM x r om = torusBM (torusBM x s om) (r - s) ...`
    have hbm_split : ∀ (x : UnitAddTorus (Fin 1)) (r : ℝ), s ≤ r →
        ∀ om : ℕ → C(unitInterval, ℝ),
          torusBM x r om =
            (x + torusQuotient 1 fun _ ↦ Real.sqrt 2 *
                truncPath s.toNNReal (gluedWienerPath om) s.toNNReal) +
              torusQuotient 1 fun _ ↦
                Real.sqrt 2 * shiftPath s.toNNReal (gluedWienerPath om) (r - s).toNNReal := by
      intro x r hsr om
      rw [torusBM_apply, truncPath_apply, min_self, shiftPath_apply]
      have hnn : s.toNNReal + (r - s).toNNReal = r.toNNReal := by
        ext
        simp only [NNReal.coe_add, Real.coe_toNNReal s hs,
          Real.coe_toNNReal (r - s) (sub_nonneg.mpr hsr),
          Real.coe_toNNReal r (hs.trans hsr)]
        ring
      rw [hnn, gluedWienerPath_apply, gluedWienerPath_apply, add_assoc]
      congr 1; ext i; simp only [torusQuotient_apply, Pi.add_apply]
      have hring : Real.sqrt 2 * gluedWienerProcess r.toNNReal om =
          Real.sqrt 2 * gluedWienerProcess s.toNNReal om +
            Real.sqrt 2 * (gluedWienerProcess r.toNNReal om -
              gluedWienerProcess s.toNNReal om) := by ring
      rw [hring, QuotientAddGroup.mk_add]
    filter_upwards [hev_in, hev_out, hIoc_ev, hcross_ev'] with ε hε_in hε_out hεIoc hε_cross x
    -- Step A: Unrenormalized Markov factorization `I₀(x) = P_s (f 0 * H₀) x`
    have hI0_eq : ∫ om, w₀ (torusBM x t om) * (∏ k : Fin (m + 1), f k (torusBM x (u k) om))
          ∂stdWienerInfinitePi = torusHeatFlow1D (fun y ↦ f 0 y * H₀ y) s x := by
      let G₀ : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) → ℝ := fun q ↦
        let y : UnitAddTorus (Fin 1) := x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * q.1 s.toNNReal
        f 0 y * (w₀ (y + torusQuotient 1 fun _ ↦ Real.sqrt 2 * q.2 t'.toNNReal) *
          ∏ k : Fin m, f' k (y + torusQuotient 1 fun _ ↦ Real.sqrt 2 * q.2 (u' k).toNNReal))
      have hy_c : Continuous fun q : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) ↦
          x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * q.1 s.toNNReal :=
        continuous_const.add ((isOpenQuotientMap_torusQuotient 1).continuous.comp
          (continuous_pi fun _ ↦ continuous_const.mul
            ((continuous_eval_const s.toNNReal).comp continuous_fst)))
      have hG₀_c : Continuous G₀ :=
        ((hf 0).comp hy_c).mul
          ((hw₀.comp (hy_c.add ((isOpenQuotientMap_torusQuotient 1).continuous.comp
            (continuous_pi fun _ ↦ continuous_const.mul
              ((continuous_eval_const t'.toNNReal).comp continuous_snd))))).mul
          (continuous_finsetProd _ fun k _ ↦
            (hf' k).comp (hy_c.add ((isOpenQuotientMap_torusQuotient 1).continuous.comp
              (continuous_pi fun _ ↦ continuous_const.mul
                ((continuous_eval_const (u' k).toNNReal).comp continuous_snd))))))
      have hG₀_int : Integrable (fun p : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) ↦
          G₀ (truncPath s.toNNReal (gluedWienerPath p.1), gluedWienerPath p.2))
          (stdWienerInfinitePi.prod stdWienerInfinitePi) :=
        Integrable.of_bound
          (hG₀_c.measurable.comp (((measurable_truncPath s.toNNReal).comp
            (measurable_gluedWienerPath.comp measurable_fst)).prodMk
            (measurable_gluedWienerPath.comp measurable_snd))).aestronglyMeasurable
          (Mw * Mprod) (.of_forall fun p ↦ by
            dsimp only [G₀]
            rw [Real.norm_eq_abs, abs_mul, abs_mul, Finset.abs_prod]
            have hMprod_split : Mf 0 * (Mw * ∏ k : Fin m, Mf k.succ) = Mw * Mprod := by
              dsimp only [Mprod]; rw [Fin.prod_univ_succ]; ring
            rw [← hMprod_split]
            exact mul_le_mul (hMf 0 _)
              (mul_le_mul (hMw _)
                (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ hMf k.succ _)
                (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hMw_nn)
              (by positivity) hMf0_nn)
      have hpt0 : ∀ om, w₀ (torusBM x t om) * (∏ k : Fin (m + 1), f k (torusBM x (u k) om)) =
          G₀ (truncPath s.toNNReal (gluedWienerPath om),
            shiftPath s.toNNReal (gluedWienerPath om)) := fun om ↦ by
        rw [Fin.prod_univ_succ]
        dsimp only [G₀, f']
        have hs0 : torusBM x (u 0) om =
            x + torusQuotient 1 fun _ ↦
              Real.sqrt 2 * truncPath s.toNNReal (gluedWienerPath om) s.toNNReal := by
          rw [torusBM_apply, truncPath_apply, min_self, gluedWienerPath_apply]
        rw [hbm_split x t hst om, hs0]
        have hpr_eq : ∏ k : Fin m, f k.succ (torusBM x (u k.succ) om) =
            ∏ k : Fin m, f k.succ
              ((x + torusQuotient 1 fun _ ↦
                Real.sqrt 2 * truncPath s.toNNReal (gluedWienerPath om) s.toNNReal) +
                torusQuotient 1 fun _ ↦
                  Real.sqrt 2 * shiftPath s.toNNReal (gluedWienerPath om) (u' k).toNNReal) :=
          Finset.prod_congr rfl fun k _ ↦ congrArg (f k.succ)
            (hbm_split x (u k.succ) (hu_mono (Fin.zero_le k.succ)) om)
        rw [hpr_eq]; ring
      rw [integral_congr_ae (.of_forall hpt0),
        integral_truncPath_shiftPath s.toNNReal hG₀_c.measurable hG₀_int,
        ← integral_torusBM_eq_torusHeatFlow1D hs hg₀_c x]
      refine integral_congr_ae (.of_forall fun om₁ ↦ ?_)
      dsimp only [G₀, H₀]
      have hy_eq : x + torusQuotient 1 (fun _ ↦ Real.sqrt 2 *
          truncPath s.toNNReal (gluedWienerPath om₁) s.toNNReal) = torusBM x s om₁ := by
        rw [torusBM_apply, truncPath_apply, min_self, gluedWienerPath_apply]
      rw [hy_eq, integral_const_mul]
      congr 1; refine integral_congr_ae (.of_forall fun om₂ ↦ ?_)
      simp only [torusBM_apply, gluedWienerPath_apply]
    -- Step B: Split `renormFactor ρ ε t` into `Φ(s) * Φ(t', θ_s) * exp(crossQuad)`
    obtain ⟨Et, hEt_nn, hEt⟩ := exists_bound_renormFactor hρ.1 ε ht
    obtain ⟨Es, hEs_nn, hEs⟩ := exists_bound_renormFactor hρ.1 ε hs
    obtain ⟨Et', hEt'_nn, hEt'⟩ := exists_bound_renormFactor hρ.1 ε ht'
    have hphi_t_c := continuous_renormFactor hρ.1 ε ht
    have hphi_s_c := continuous_renormFactor hρ.1 ε hs
    have hphi_t'_c := continuous_renormFactor hρ.1 ε ht'
    let I_full : ℝ := ∫ om, w₀ (torusBM x t om) * renormFactor ρ ε t (gluedWienerPath om) *
      (∏ k : Fin (m + 1), f k (torusBM x (u k) om)) ∂stdWienerInfinitePi
    let I_fac : ℝ := ∫ om, w₀ (torusBM x t om) *
      (renormFactor ρ ε s (gluedWienerPath om) *
        renormFactor ρ ε t' (shiftPath s.toNNReal (gluedWienerPath om))) *
      (∏ k : Fin (m + 1), f k (torusBM x (u k) om)) ∂stdWienerInfinitePi
    let I_mid : ℝ := ∫ om₁, f 0 (torusBM x s om₁) * H₀ (torusBM x s om₁) *
      renormFactor ρ ε s (gluedWienerPath om₁) ∂stdWienerInfinitePi
    -- B1: Bound `|I_full - I_fac| ≤ η / 3`
    have hB1 : |I_full - I_fac| ≤ η / 3 := by
      have hint_full : Integrable (fun om ↦ w₀ (torusBM x t om) *
          renormFactor ρ ε t (gluedWienerPath om) *
          (∏ k : Fin (m + 1), f k (torusBM x (u k) om))) stdWienerInfinitePi :=
        Integrable.of_bound
          ((((hw₀.measurable.comp (measurable_torusBM x t)).mul
            (hphi_t_c.measurable.comp measurable_gluedWienerPath)).mul
            (Finset.measurable_prod _ fun k _ ↦
              (hf k).measurable.comp (measurable_torusBM x (u k)))).aestronglyMeasurable)
          (Mw * Et * Mprod) (.of_forall fun om ↦ by
            have hp : 0 < renormFactor ρ ε t (gluedWienerPath om) := by
              rw [renormFactor_apply]; exact Real.exp_pos _
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hp, Finset.abs_prod]
            exact mul_le_mul (mul_le_mul (hMw _) (hEt _) hp.le hMw_nn)
              (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ hMf k _)
              (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity))
      have hint_fac : Integrable (fun om ↦ w₀ (torusBM x t om) *
          (renormFactor ρ ε s (gluedWienerPath om) *
            renormFactor ρ ε t' (shiftPath s.toNNReal (gluedWienerPath om))) *
          (∏ k : Fin (m + 1), f k (torusBM x (u k) om))) stdWienerInfinitePi :=
        Integrable.of_bound
          ((((hw₀.measurable.comp (measurable_torusBM x t)).mul
            ((hphi_s_c.measurable.comp measurable_gluedWienerPath).mul
              (hphi_t'_c.measurable.comp
                ((measurable_shiftPath s.toNNReal).comp measurable_gluedWienerPath)))).mul
            (Finset.measurable_prod _ fun k _ ↦
              (hf k).measurable.comp (measurable_torusBM x (u k)))).aestronglyMeasurable)
          (Mw * (Es * Et') * Mprod) (.of_forall fun om ↦ by
            have hp1 : 0 < renormFactor ρ ε s (gluedWienerPath om) := by
              rw [renormFactor_apply]; exact Real.exp_pos _
            have hp2 : 0 < renormFactor ρ ε t' (shiftPath s.toNNReal (gluedWienerPath om)) := by
              rw [renormFactor_apply]; exact Real.exp_pos _
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos hp1, abs_of_pos hp2,
              Finset.abs_prod]
            exact mul_le_mul (mul_le_mul (hMw _) (mul_le_mul (hEs _) (hEt' _) hp2.le hEs_nn)
              (mul_nonneg hp1.le hp2.le) hMw_nn)
              (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ hMf k _)
              (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity))
      have hint_phit : Integrable (fun om ↦ renormFactor ρ ε t (gluedWienerPath om))
          stdWienerInfinitePi :=
        Integrable.of_bound
          (hphi_t_c.measurable.comp measurable_gluedWienerPath).aestronglyMeasurable
          Et (.of_forall fun om ↦ by
            have hp : 0 < renormFactor ρ ε t (gluedWienerPath om) := by
              rw [renormFactor_apply]; exact Real.exp_pos _
            rw [Real.norm_of_nonneg hp.le]; exact hEt _)
      dsimp only [I_full, I_fac]
      rw [← integral_sub hint_full hint_fac]
      refine (abs_integral_le_integral_abs).trans ?_
      have hpt_bd : ∀ om, |w₀ (torusBM x t om) * renormFactor ρ ε t (gluedWienerPath om) *
          (∏ k : Fin (m + 1), f k (torusBM x (u k) om)) -
          w₀ (torusBM x t om) * (renormFactor ρ ε s (gluedWienerPath om) *
            renormFactor ρ ε t' (shiftPath s.toNNReal (gluedWienerPath om))) *
          (∏ k : Fin (m + 1), f k (torusBM x (u k) om))| ≤
          (Mw * Mprod * (Real.exp (Kq * ε) * (Kq * ε))) *
            renormFactor ρ ε t (gluedWienerPath om) := fun om ↦ by
        set γ := gluedWienerPath om
        have hfac := renormFactor_eq_mul_mul_exp_crossQuad hρ.1 ε hs hst γ
        have hp_t : 0 < renormFactor ρ ε t γ := by rw [renormFactor_apply]; exact Real.exp_pos _
        have hcq : |crossQuad ρ ε s t γ| ≤ Kq * ε :=
          (abs_crossQuad_le_eps_and_sqrt hρ.1 hR₀ hMK hper_bd hεIoc hs hst γ).1
        have hdiff_phi : renormFactor ρ ε t γ -
            renormFactor ρ ε s γ * renormFactor ρ ε t' (shiftPath s.toNNReal γ) =
            renormFactor ρ ε t γ * (1 - Real.exp (-crossQuad ρ ε s t γ)) := by
          have hexp_mul : Real.exp (crossQuad ρ ε s t γ) * Real.exp (-crossQuad ρ ε s t γ) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          have hinv : renormFactor ρ ε s γ * renormFactor ρ ε t' (shiftPath s.toNNReal γ) =
              renormFactor ρ ε t γ * Real.exp (-crossQuad ρ ε s t γ) := by
            rw [hfac, mul_assoc, hexp_mul, mul_one]
          rw [hinv]; ring
        have hexp_bd : |1 - Real.exp (-crossQuad ρ ε s t γ)| ≤ Real.exp (Kq * ε) * (Kq * ε) := by
          rw [abs_sub_comm]
          have hneg : |-crossQuad ρ ε s t γ| ≤ Kq * ε := by rw [abs_neg]; exact hcq
          -- `|e^z - 1| ≤ |z| * e^{|z|}` via MVT or convexity
          have h2 : |Real.exp (-crossQuad ρ ε s t γ) - 1| ≤
              |-crossQuad ρ ε s t γ| * Real.exp |-crossQuad ρ ε s t γ| := by
            by_cases hz : 0 ≤ -crossQuad ρ ε s t γ
            · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hz)), abs_of_nonneg hz]
              have hle := Real.add_one_le_exp (-(-crossQuad ρ ε s t γ))
              have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-crossQuad ρ ε s t γ)).le
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
              nlinarith [Real.exp_pos (-crossQuad ρ ε s t γ)]
            · push Not at hz
              rw [abs_of_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr hz)), abs_of_neg hz]
              have hle := Real.add_one_le_exp (-crossQuad ρ ε s t γ)
              have he_ge : 1 ≤ Real.exp (-(-crossQuad ρ ε s t γ)) := Real.one_le_exp (by linarith)
              nlinarith
          exact h2.trans (by
            rw [mul_comm]
            exact mul_le_mul (Real.exp_le_exp.mpr hneg) hneg (abs_nonneg _)
              (Real.exp_pos _).le)
        have hrew : w₀ (torusBM x t om) * renormFactor ρ ε t γ *
            (∏ k : Fin (m + 1), f k (torusBM x (u k) om)) -
            w₀ (torusBM x t om) *
              (renormFactor ρ ε s γ * renormFactor ρ ε t' (shiftPath s.toNNReal γ)) *
            (∏ k : Fin (m + 1), f k (torusBM x (u k) om)) =
            w₀ (torusBM x t om) * (∏ k : Fin (m + 1), f k (torusBM x (u k) om)) *
              (renormFactor ρ ε t γ -
                renormFactor ρ ε s γ * renormFactor ρ ε t' (shiftPath s.toNNReal γ)) := by ring
        rw [hrew, hdiff_phi, abs_mul, abs_mul, abs_mul, Finset.abs_prod, abs_of_pos hp_t]
        have hwf : |w₀ (torusBM x t om)| * (∏ k : Fin (m + 1), |f k (torusBM x (u k) om)|) ≤
            Mw * Mprod :=
          mul_le_mul (hMw _) (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ hMf k _)
            (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hMw_nn
        calc |w₀ (torusBM x t om)| * (∏ k : Fin (m + 1), |f k (torusBM x (u k) om)|) *
              (renormFactor ρ ε t γ * |1 - Real.exp (-crossQuad ρ ε s t γ)|)
            ≤ (Mw * Mprod) * (renormFactor ρ ε t γ * (Real.exp (Kq * ε) * (Kq * ε))) :=
              mul_le_mul hwf (mul_le_mul_of_nonneg_left hexp_bd hp_t.le)
                (by positivity) (by positivity)
          _ = (Mw * Mprod * (Real.exp (Kq * ε) * (Kq * ε))) * renormFactor ρ ε t γ := by ring
      calc ∫ om, |w₀ (torusBM x t om) * renormFactor ρ ε t (gluedWienerPath om) *
              (∏ k : Fin (m + 1), f k (torusBM x (u k) om)) -
              w₀ (torusBM x t om) * (renormFactor ρ ε s (gluedWienerPath om) *
                renormFactor ρ ε t' (shiftPath s.toNNReal (gluedWienerPath om))) *
              (∏ k : Fin (m + 1), f k (torusBM x (u k) om))| ∂stdWienerInfinitePi
          ≤ ∫ om, (Mw * Mprod * (Real.exp (Kq * ε) * (Kq * ε))) *
              renormFactor ρ ε t (gluedWienerPath om) ∂stdWienerInfinitePi :=
            integral_mono (hint_full.sub hint_fac).abs (hint_phit.const_mul _) hpt_bd
        _ = (Mw * Mprod * (Real.exp (Kq * ε) * (Kq * ε))) *
              ∫ om, renormFactor ρ ε t (gluedWienerPath om) ∂stdWienerInfinitePi :=
            integral_const_mul _ _
        _ ≤ (Mw * Mprod * (Real.exp (Kq * ε) * (Kq * ε))) * C₁_t :=
            mul_le_mul_of_nonneg_left
              (by simpa only [pow_one] using (hL1_t ε hεIoc t ⟨ht, le_rfl⟩).2)
              (mul_nonneg (mul_nonneg hMw_nn hMprod_nn)
                (mul_nonneg (Real.exp_pos _).le (mul_nonneg hKq_nn hεIoc.1.le)))
        _ = Mw * Mprod * C₁_t * (Real.exp (Kq * ε) * (Kq * ε)) := by ring
        _ ≤ |Mw * Mprod * C₁_t * (Real.exp (Kq * ε) * (Kq * ε))| := le_abs_self _
        _ ≤ η / 3 := hε_cross.le
    -- B2: Markov factorization of `I_fac` and comparison with `I_mid`
    have hIfac_eq : I_fac = ∫ om₁, f 0 (torusBM x s om₁) * Hε ε (torusBM x s om₁) *
        renormFactor ρ ε s (gluedWienerPath om₁) ∂stdWienerInfinitePi := by
      let Gε : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) → ℝ := fun q ↦
        let y : UnitAddTorus (Fin 1) := x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * q.1 s.toNNReal
        f 0 y * renormFactor ρ ε s q.1 *
          (w₀ (y + torusQuotient 1 fun _ ↦ Real.sqrt 2 * q.2 t'.toNNReal) *
            renormFactor ρ ε t' q.2 *
            ∏ k : Fin m, f' k (y + torusQuotient 1 fun _ ↦ Real.sqrt 2 * q.2 (u' k).toNNReal))
      have hy_c : Continuous fun q : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) ↦
          x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * q.1 s.toNNReal :=
        continuous_const.add ((isOpenQuotientMap_torusQuotient 1).continuous.comp
          (continuous_pi fun _ ↦ continuous_const.mul
            ((continuous_eval_const s.toNNReal).comp continuous_fst)))
      have hGε_c : Continuous Gε :=
        (((hf 0).comp hy_c).mul (hphi_s_c.comp continuous_fst)).mul
          (((hw₀.comp (hy_c.add ((isOpenQuotientMap_torusQuotient 1).continuous.comp
            (continuous_pi fun _ ↦ continuous_const.mul
              ((continuous_eval_const t'.toNNReal).comp continuous_snd))))).mul
            (hphi_t'_c.comp continuous_snd)).mul
          (continuous_finsetProd _ fun k _ ↦
            (hf' k).comp (hy_c.add ((isOpenQuotientMap_torusQuotient 1).continuous.comp
              (continuous_pi fun _ ↦ continuous_const.mul
                ((continuous_eval_const (u' k).toNNReal).comp continuous_snd))))))
      have hGε_int : Integrable (fun p : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) ↦
          Gε (truncPath s.toNNReal (gluedWienerPath p.1), gluedWienerPath p.2))
          (stdWienerInfinitePi.prod stdWienerInfinitePi) :=
        Integrable.of_bound
          (hGε_c.measurable.comp (((measurable_truncPath s.toNNReal).comp
            (measurable_gluedWienerPath.comp measurable_fst)).prodMk
            (measurable_gluedWienerPath.comp measurable_snd))).aestronglyMeasurable
          (Mw * (Es * Et') * Mprod) (.of_forall fun p ↦ by
            dsimp only [Gε]
            have hp1 : 0 < renormFactor ρ ε s (truncPath s.toNNReal (gluedWienerPath p.1)) := by
              rw [renormFactor_apply]; exact Real.exp_pos _
            have hp2 : 0 < renormFactor ρ ε t' (gluedWienerPath p.2) := by
              rw [renormFactor_apply]; exact Real.exp_pos _
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hp1,
              abs_of_pos hp2, Finset.abs_prod]
            have hMprod_split : (Mf 0 * Es) * (Mw * Et' * ∏ k : Fin m, Mf k.succ) =
                Mw * (Es * Et') * Mprod := by
              dsimp only [Mprod]; rw [Fin.prod_univ_succ]; ring
            rw [← hMprod_split]
            exact mul_le_mul (mul_le_mul (hMf 0 _) (hEs _) hp1.le hMf0_nn)
              (mul_le_mul (mul_le_mul (hMw _) (hEt' _) hp2.le hMw_nn)
                (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ hMf k.succ _)
                (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity))
              (by positivity) (by positivity))
      have hphi_trunc : ∀ om, renormFactor ρ ε s (truncPath s.toNNReal (gluedWienerPath om)) =
          renormFactor ρ ε s (gluedWienerPath om) := fun om ↦ by
        simp only [renormFactor_apply, pathQuad_apply]
        congr 1; congr 1; congr 1
        refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
        refine setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ?_
        have hu' : u.toNNReal ≤ s.toNNReal := Real.toNNReal_le_toNNReal hu.2
        have hv' : v.toNNReal ≤ s.toNNReal := Real.toNNReal_le_toNNReal hv.2
        simp only [truncPath_apply, min_eq_left hu', min_eq_left hv']
      have hpt_fac : ∀ om, w₀ (torusBM x t om) *
          (renormFactor ρ ε s (gluedWienerPath om) *
            renormFactor ρ ε t' (shiftPath s.toNNReal (gluedWienerPath om))) *
          (∏ k : Fin (m + 1), f k (torusBM x (u k) om)) =
          Gε (truncPath s.toNNReal (gluedWienerPath om),
            shiftPath s.toNNReal (gluedWienerPath om)) := fun om ↦ by
        rw [Fin.prod_univ_succ]
        dsimp only [Gε, f']
        have hs0 : torusBM x (u 0) om =
            x + torusQuotient 1 fun _ ↦
              Real.sqrt 2 * truncPath s.toNNReal (gluedWienerPath om) s.toNNReal := by
          rw [torusBM_apply, truncPath_apply, min_self, gluedWienerPath_apply]
        rw [hbm_split x t hst om, hs0, hphi_trunc om]
        have hpr_eq : ∏ k : Fin m, f k.succ (torusBM x (u k.succ) om) =
            ∏ k : Fin m, f k.succ
              ((x + torusQuotient 1 fun _ ↦
                Real.sqrt 2 * truncPath s.toNNReal (gluedWienerPath om) s.toNNReal) +
                torusQuotient 1 fun _ ↦
                  Real.sqrt 2 * shiftPath s.toNNReal (gluedWienerPath om) (u' k).toNNReal) :=
          Finset.prod_congr rfl fun k _ ↦ congrArg (f k.succ)
            (hbm_split x (u k.succ) (hu_mono (Fin.zero_le k.succ)) om)
        rw [hpr_eq]; ring
      dsimp only [I_fac]
      rw [integral_congr_ae (.of_forall hpt_fac),
        integral_truncPath_shiftPath s.toNNReal hGε_c.measurable hGε_int]
      refine integral_congr_ae (.of_forall fun om₁ ↦ ?_)
      dsimp only [Gε, Hε]
      have hy_eq : x + torusQuotient 1 (fun _ ↦ Real.sqrt 2 *
          truncPath s.toNNReal (gluedWienerPath om₁) s.toNNReal) = torusBM x s om₁ := by
        rw [torusBM_apply, truncPath_apply, min_self, gluedWienerPath_apply]
      rw [hy_eq, hphi_trunc om₁, integral_const_mul]
      have hinner : ∫ om₂, w₀ (torusBM x s om₁ + torusQuotient 1 fun _ ↦
            Real.sqrt 2 * gluedWienerPath om₂ t'.toNNReal) *
          renormFactor ρ ε t' (gluedWienerPath om₂) *
          ∏ k : Fin m, f' k (torusBM x s om₁ + torusQuotient 1 fun _ ↦
            Real.sqrt 2 * gluedWienerPath om₂ (u' k).toNNReal) ∂stdWienerInfinitePi =
          ∫ om₂, w₀ (torusBM (torusBM x s om₁) t' om₂) *
            renormFactor ρ ε t' (gluedWienerPath om₂) *
            ∏ k : Fin m, f' k (torusBM (torusBM x s om₁) (u' k) om₂) ∂stdWienerInfinitePi :=
        integral_congr_ae (.of_forall fun om₂ ↦ by simp only [torusBM_apply, gluedWienerPath_apply])
      rw [hinner]; ring
    have hB2 : |I_fac - I_mid| ≤ η / 3 := by
      have hHε_c : Continuous (Hε ε) := by
        refine continuous_of_dominated (bound := fun _ ↦ Mw * Et' * ∏ k : Fin m, Mf k.succ) ?_ ?_
          (integrable_const _) (.of_forall fun om₂ ↦ ?_)
        · intro y
          exact (((hw₀.measurable.comp (measurable_torusBM y t')).mul
            (hphi_t'_c.measurable.comp measurable_gluedWienerPath)).mul
            (Finset.measurable_prod _ fun k _ ↦
              (hf' k).measurable.comp (measurable_torusBM y (u' k)))).aestronglyMeasurable
        · intro y
          refine .of_forall fun om₂ ↦ ?_
          have hp2 : 0 < renormFactor ρ ε t' (gluedWienerPath om₂) := by
            rw [renormFactor_apply]; exact Real.exp_pos _
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hp2, Finset.abs_prod]
          exact mul_le_mul (mul_le_mul (hMw _) (hEt' _) hp2.le hMw_nn)
            (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ hMf k.succ _)
            (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
        · have hbm_c : ∀ r : ℝ, Continuous fun y : UnitAddTorus (Fin 1) ↦ torusBM y r om₂ :=
            fun r ↦ by
              have heq : (fun y : UnitAddTorus (Fin 1) ↦ torusBM y r om₂) =
                  fun y ↦ y + torusBM 0 r om₂ :=
                funext fun y ↦ by simp only [torusBM_apply, zero_add]
              rw [heq]; exact continuous_id.add continuous_const
          exact ((hw₀.comp (hbm_c t')).mul continuous_const).mul
            (continuous_finsetProd _ fun k _ ↦ (hf' k).comp (hbm_c (u' k)))
      obtain ⟨MHε, hMHε⟩ := isCompact_univ.exists_bound_of_continuousOn hHε_c.continuousOn
      obtain ⟨MH₀, hMH₀⟩ := isCompact_univ.exists_bound_of_continuousOn hH₀_c.continuousOn
      have hint_1 : Integrable (fun om₁ ↦ f 0 (torusBM x s om₁) * Hε ε (torusBM x s om₁) *
          renormFactor ρ ε s (gluedWienerPath om₁)) stdWienerInfinitePi :=
        Integrable.of_bound
          ((((hf 0).measurable.comp (measurable_torusBM x s)).mul
            (hHε_c.measurable.comp (measurable_torusBM x s))).mul
            (hphi_s_c.measurable.comp measurable_gluedWienerPath)).aestronglyMeasurable
          (Mf 0 * max 0 MHε * Es) (.of_forall fun om₁ ↦ by
            have hp : 0 < renormFactor ρ ε s (gluedWienerPath om₁) := by
              rw [renormFactor_apply]; exact Real.exp_pos _
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hp]
            exact mul_le_mul (mul_le_mul (hMf 0 _)
              ((Real.norm_eq_abs _ ▸ hMHε _ (mem_univ _)).trans (le_max_right 0 MHε))
              (abs_nonneg _) (hMf_nn 0)) (hEs _) hp.le (by positivity))
      have hint_2 : Integrable (fun om₁ ↦ f 0 (torusBM x s om₁) * H₀ (torusBM x s om₁) *
          renormFactor ρ ε s (gluedWienerPath om₁)) stdWienerInfinitePi :=
        Integrable.of_bound
          ((((hf 0).measurable.comp (measurable_torusBM x s)).mul
            (hH₀_c.measurable.comp (measurable_torusBM x s))).mul
            (hphi_s_c.measurable.comp measurable_gluedWienerPath)).aestronglyMeasurable
          (Mf 0 * max 0 MH₀ * Es) (.of_forall fun om₁ ↦ by
            have hp : 0 < renormFactor ρ ε s (gluedWienerPath om₁) := by
              rw [renormFactor_apply]; exact Real.exp_pos _
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hp]
            exact mul_le_mul (mul_le_mul (hMf 0 _)
              ((Real.norm_eq_abs _ ▸ hMH₀ _ (mem_univ _)).trans (le_max_right 0 MH₀))
              (abs_nonneg _) (hMf_nn 0)) (hEs _) hp.le (by positivity))
      have hint_phis : Integrable (fun om₁ ↦ renormFactor ρ ε s (gluedWienerPath om₁))
          stdWienerInfinitePi :=
        Integrable.of_bound
          (hphi_s_c.measurable.comp measurable_gluedWienerPath).aestronglyMeasurable
          Es (.of_forall fun om₁ ↦ by
            have hp : 0 < renormFactor ρ ε s (gluedWienerPath om₁) := by
              rw [renormFactor_apply]; exact Real.exp_pos _
            rw [Real.norm_of_nonneg hp.le]; exact hEs _)
      rw [hIfac_eq]
      dsimp only [I_mid]
      rw [← integral_sub hint_1 hint_2]
      refine (abs_integral_le_integral_abs).trans ?_
      have hpt : ∀ om₁, |f 0 (torusBM x s om₁) * Hε ε (torusBM x s om₁) *
          renormFactor ρ ε s (gluedWienerPath om₁) -
          f 0 (torusBM x s om₁) * H₀ (torusBM x s om₁) *
          renormFactor ρ ε s (gluedWienerPath om₁)| ≤
          (Mf 0 * α_in) * renormFactor ρ ε s (gluedWienerPath om₁) := fun om₁ ↦ by
        have hp : 0 < renormFactor ρ ε s (gluedWienerPath om₁) := by
          rw [renormFactor_apply]; exact Real.exp_pos _
        have hrew : f 0 (torusBM x s om₁) * Hε ε (torusBM x s om₁) *
            renormFactor ρ ε s (gluedWienerPath om₁) -
            f 0 (torusBM x s om₁) * H₀ (torusBM x s om₁) *
            renormFactor ρ ε s (gluedWienerPath om₁) =
            (f 0 (torusBM x s om₁) * (Hε ε (torusBM x s om₁) - H₀ (torusBM x s om₁))) *
              renormFactor ρ ε s (gluedWienerPath om₁) := by ring
        rw [hrew, abs_mul, abs_mul, abs_of_pos hp]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hMf 0 _) (hε_in (torusBM x s om₁)) (abs_nonneg _) (hMf_nn 0)) hp.le
      calc ∫ om₁, |f 0 (torusBM x s om₁) * Hε ε (torusBM x s om₁) *
              renormFactor ρ ε s (gluedWienerPath om₁) -
              f 0 (torusBM x s om₁) * H₀ (torusBM x s om₁) *
              renormFactor ρ ε s (gluedWienerPath om₁)| ∂stdWienerInfinitePi
          ≤ ∫ om₁, (Mf 0 * α_in) * renormFactor ρ ε s (gluedWienerPath om₁)
              ∂stdWienerInfinitePi :=
            integral_mono (hint_1.sub hint_2).abs (hint_phis.const_mul _) hpt
        _ = (Mf 0 * α_in) * ∫ om₁, renormFactor ρ ε s (gluedWienerPath om₁)
              ∂stdWienerInfinitePi := integral_const_mul _ _
        _ ≤ (Mf 0 * α_in) * C₁_s :=
            mul_le_mul_of_nonneg_left
              (by simpa only [pow_one] using (hL1_s ε hεIoc s ⟨hs, le_rfl⟩).2) (by positivity)
        _ ≤ η / 3 := by
            dsimp only [α_in]
            have hden1 : 0 < Mf 0 * C₁_s + 1 := by positivity
            have hle : Mf 0 * C₁_s ≤ Mf 0 * C₁_s + 1 := by linarith
            calc Mf 0 * (η / (3 * (Mf 0 * C₁_s + 1))) * C₁_s
                = (η / 3) * (Mf 0 * C₁_s / (Mf 0 * C₁_s + 1)) := by
                  field_simp [hden1.ne']
              _ ≤ (η / 3) * 1 := mul_le_mul_of_nonneg_left
                  ((div_le_one hden1).mpr hle) (by linarith)
              _ = η / 3 := mul_one _
    -- B3: Outer `m = 0` convergence `|I_mid - P_s(f 0 * H₀)(x)| ≤ η / 3`
    have hB3 : |I_mid - torusHeatFlow1D (fun y ↦ f 0 y * H₀ y) s x| ≤ η / 3 := hε_out x
    -- Combine B1 + B2 + B3
    rw [hI0_eq]
    have htri1 := abs_sub_le I_full I_fac (torusHeatFlow1D (fun y ↦ f 0 y * H₀ y) s x)
    have htri2 := abs_sub_le I_fac I_mid (torusHeatFlow1D (fun y ↦ f 0 y * H₀ y) s x)
    linarith

end MultiTimeUniformLimit

end ProbabilityTheory.KpzColeHopf
