module

public import PaperLib.Dynamics.NonautonomousDichotomy.FlatFlowBounds

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno
import TauCeti.Analysis.Calculus.ContDiff.FTaylorSeries
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory

/-!
# Spatial $C^m$ Regularity and Exponential Derivative Bounds for Mild Carathéodory Flows

This module proves spatial $C^m$ regularity and sharp exponential derivative growth estimates for
the global mild Carathéodory flow $U$ of an invertible whole-line linear evolution family $T$
satisfying $\|T(t, s)\| \le K e^{a |t - s|}$ ($0 \le K$, $0 \le a$) perturbed by a
$C^{m+1}$-Carathéodory nonlinearity $g : \mathbb{R} \to E \to E$ with uniform derivative bounds up
to order $m + 1$ and global Lipschitz constant $L \le 1$:

- `flatConjMildFlow_contDiff`: for all $\tau, t \in \mathbb{R}$, $z \mapsto U(\tau, t) z$ is
  $C^m$ on $E$ and $\sigma \mapsto D_z^j U(\sigma, t) z$ is continuous ($j \le m$), proved by
  showing that the spatial derivatives of the anchored Picard iterates have uniformly bounded
  exponentially weighted norms (independent of the iterate index $n$) and form a Cauchy sequence
  in `HasFTaylorSeriesUpToOn.of_tendstoLocallyUniformlyOn`;
- `flatConjMildFlow_iteratedFDeriv_bound`: for every $1 \le j \le m$, there exists $C_j \ge 0$
  such that $\|D_z^j U(\tau, t) z\| \le C_j e^{j (a + K + 1) |\tau - t|}$ for all $\tau, t, z$,
  where the growth rate $a + K + 1$ depends only on $a$ and $K$ (independent of $g$ and $M_g$).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ContDiff Interval NNReal Pointwise Topology

namespace Dynamics

section FlowSmooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma anchoredParamPicard_flow_smooth_and_bound_pos {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) {K a : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hbound : ∀ t s : ℝ, ‖T t s‖ ≤ K * Real.exp (a * |t - s|))
    {m : ℕ} (hm1 : 1 ≤ m) {g : ℝ → E → E}
    (hg_meas : ∀ y : E, AEStronglyMeasurable (fun r ↦ g r y) volume)
    (hg_diff : ∀ᵐ r ∂volume, ContDiff ℝ ((m + 1 : ℕ) : ℕ∞) (g r))
    {M₀ M_g L : ℝ} (hMg : 0 ≤ M_g) (hL_nn : 0 ≤ L) (hL_le : L ≤ 1)
    (hg_bd0 : ∀ᵐ r ∂volume, ∀ y : E, ‖g r y‖ ≤ M₀ + L * ‖y‖)
    (hg_lip : ∀ᵐ r ∂volume, ∀ x y : E, ‖g r x - g r y‖ ≤ L * ‖x - y‖)
    (hg_bd : ∀ᵐ r ∂volume, ∀ j, 1 ≤ j → j ≤ m + 1 → ∀ y : E,
      ‖iteratedFDeriv ℝ j (g r) y‖ ≤ M_g)
    {U : ℝ → ℝ → E → E} (hU : IsMildCaratheodoryFlow T g U) :
    (∀ τ t : ℝ, ContDiff ℝ (m : ℕ∞) (U τ t)) ∧
    (∀ j ≤ m, ∀ t : ℝ, ∀ z : E, Continuous (fun σ ↦ iteratedFDeriv ℝ j (U σ t) z)) ∧
    (∀ j, 1 ≤ j → j ≤ m → ∃ C_j : ℝ, 0 ≤ C_j ∧
      ∀ τ t : ℝ, ∀ z : E,
        ‖iteratedFDeriv ℝ j (U τ t) z‖ ≤ C_j * Real.exp (j * (a + K + 1) * |τ - t|)) := by
  have hg_diff_m : ∀ᵐ r ∂volume, ContDiff ℝ (m : ℕ∞) (g r) :=
    hg_diff.mono fun _ hr ↦ hr.of_le (mod_cast Nat.le_succ m)
  have hg_lip1 : ∀ᵐ r ∂volume, ∀ y : E, ‖iteratedFDeriv ℝ 1 (g r) y‖ ≤ L :=
    hg_lip.mono fun _ hr y ↦ flatConj_norm_iteratedFDeriv_one_le_of_lipschitz hL_nn hr y
  have hg_bd_m : ∀ᵐ r ∂volume, ∀ j, 1 ≤ j → j ≤ m → ∀ y : E,
      ‖iteratedFDeriv ℝ j (g r) y‖ ≤ M_g :=
    hg_bd.mono fun _ hr j hj1 hjm y ↦ hr j hj1 (hjm.trans (Nat.le_succ m)) y
  obtain ⟨C_bd, hC_bd_nn, hC_bd⟩ := anchoredParamPicard_flow_iteratedFDeriv_bound hT hK ha hbound
    hm1 hg_meas hg_diff_m hMg hL_nn hL_le hg_bd0 hg_lip1 hg_bd_m
  have hloc_conv : ∀ c d t R : ℝ, c ≤ d → t ∈ Icc c d → 0 < R →
      (∀ r ∈ Icc c d, ContDiffOn ℝ (m : ℕ∞) (U r t) (Metric.ball 0 R)) ∧
      (∀ j ≤ m, ∀ z ∈ Metric.ball (0 : E) R,
        ContinuousOn (fun r ↦ iteratedFDeriv ℝ j (U r t) z) (Icc c d)) ∧
      (∀ j, 1 ≤ j → j ≤ m → ∀ r ∈ Icc c d, ∀ z ∈ Metric.ball (0 : E) R,
        ‖iteratedFDeriv ℝ j (U r t) z‖ ≤ C_bd j * Real.exp (j * (a + K + 1) * |r - t|)) := by
    intro c d t R hcd ht hR
    set u_n : ℕ → ℝ → E → E := fun n ↦ (anchoredParamPicard T g t)^[n] (fun _ z ↦ z)
    set U_n : ℕ → ℝ → E → E := fun n r z ↦ T r t (u_n n r z)
    set S_set : Set (ℝ × E) := Icc c d ×ˢ Metric.closedBall (0 : E) R
    have hS_ne : S_set.Nonempty := ⟨(t, 0), ht, Metric.mem_closedBall_self hR.le⟩
    have hS_compact : IsCompact S_set := isCompact_Icc.prod (isCompact_closedBall 0 R)
    set μ : ℝ := a + 2 * K + 2
    have hμ_pos : 0 < μ := by positivity
    have hμ_a_pos : 0 < μ - a := by dsimp only [μ]; linarith
    have hK_half : K / (μ - a) ≤ 1 / 2 := by
      rw [div_le_iff₀ hμ_a_pos]; dsimp only [μ]; linarith
    have hK_le : K / (μ - a) ≤ K := div_le_self hK (by dsimp only [μ]; linarith)
    set e : ℕ → ℕ → ℝ := fun j n ↦ sSup
      ((fun p : ℝ × E ↦ Real.exp (-μ * |p.1 - t|) *
        ‖iteratedFDeriv ℝ j (U_n (n + 1) p.1) p.2 - iteratedFDeriv ℝ j (U_n n p.1) p.2‖) ''
          S_set)
    have hU_cont_all : ∀ n, ContinuousOn (fun p : ℝ × E ↦ U_n n p.1 p.2) S_set := by
      intro n
      have h_un_diff : ∀ r ∈ Icc c d, Differentiable ℝ (u_n n r) := fun r hr ↦
        ((anchoredParamPicard_iterate_smooth hT hK ha hbound hm1 hg_meas hg_diff_m hMg hL_nn
          hg_bd0 hg_bd_m hcd ht n).1 r hr).differentiable (by
            have hm_ne : m ≠ 0 := by omega
            exact_mod_cast hm_ne)
      obtain ⟨B1, hB1_nn, hB1⟩ :=
        (anchoredParamPicard_iterate_smooth hT hK ha hbound hm1 hg_meas hg_diff_m hMg hL_nn
          hg_bd0 hg_bd_m hcd ht n).2.2.1 1 le_rfl hm1
      have hU_eq_cont : ContinuousOn (fun p : ℝ × E ↦ u_n n p.1 p.2) S_set := by
        rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
        rintro ⟨⟨r₀, z₀⟩, hr₀, hz₀⟩
        rw [Metric.continuousAt_iff]
        intro ε hε
        have hc0 := (anchoredParamPicard_iterate_smooth hT hK ha hbound hm1 hg_meas hg_diff_m
          hMg hL_nn hg_bd0 hg_bd_m hcd ht n).2.1 0 (Nat.zero_le m) z₀
        have hc0' : ContinuousOn (fun r ↦ u_n n r z₀) (Icc c d) := by
          refine ((continuousMultilinearCurryFin0 ℝ E E).continuous.comp_continuousOn hc0).congr ?_
          intro r _
          simp [u_n, iteratedFDeriv_zero_eq_comp]
        obtain ⟨δ₁, hδ₁, hδ₁_bd⟩ := Metric.continuousWithinAt_iff.mp (hc0' r₀ hr₀) (ε / 2)
          (half_pos hε)
        refine ⟨min δ₁ (ε / (2 * (B1 + 1))), lt_min hδ₁ (by positivity), ?_⟩
        rintro ⟨⟨r, z⟩, ⟨hr, hz⟩⟩ hdist
        dsimp only at hr hz
        rw [Subtype.dist_eq, Prod.dist_eq, max_lt_iff] at hdist
        have hr_dist : dist r r₀ < δ₁ := hdist.1.trans_le (min_le_left _ _)
        have hz_dist : ‖z - z₀‖ < ε / (2 * (B1 + 1)) := by
          simpa [dist_eq_norm] using hdist.2.trans_le (min_le_right _ _)
        have h1 : ‖u_n n r z - u_n n r z₀‖ ≤ B1 * ‖z - z₀‖ :=
          convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ ↦ h_un_diff r hr x)
            (fun x _ ↦ by rw [← norm_iteratedFDeriv_one]; exact hB1 r hr x)
            (mem_univ z₀) (mem_univ z)
        have h2 : ‖u_n n r z₀ - u_n n r₀ z₀‖ < ε / 2 := by
          simpa [dist_eq_norm] using hδ₁_bd hr hr_dist
        calc dist (u_n n r z) (u_n n r₀ z₀)
            = ‖u_n n r z - u_n n r₀ z₀‖ := dist_eq_norm _ _
          _ ≤ ‖u_n n r z - u_n n r z₀‖ + ‖u_n n r z₀ - u_n n r₀ z₀‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ < B1 * (ε / (2 * (B1 + 1))) + ε / 2 := by
              refine add_lt_add_of_le_of_lt (h1.trans ?_) h2
              by_cases hB0 : B1 = 0
              · subst hB0; simp only [zero_mul]; positivity
              · have hB_pos : 0 < B1 := lt_of_le_of_ne hB1_nn (Ne.symm hB0)
                exact (mul_lt_mul_of_pos_left hz_dist hB_pos).le
          _ ≤ ε / 2 + ε / 2 := by
              gcongr
              rw [mul_div_assoc', div_le_iff₀ (by positivity)]
              nlinarith
          _ = ε := add_halves ε
      have hTrt : Continuous (fun p : ℝ × E ↦ T p.1 t) :=
        (flatConj_continuous_evol_fst hT t).comp continuous_fst
      exact (ContinuousLinearMap.id ℝ
        (E →L[ℝ] E)).isBoundedBilinearMap.continuous.comp_continuousOn
        (hTrt.continuousOn.prodMk hU_eq_cont)
    have hU0_tend : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n : ℕ, ∀ p ∈ S_set,
        ‖U_n n p.1 p.2 - U p.1 t p.2‖ ≤
          C₀ * (K * Real.exp (a * (d - c)) * L * |p.1 - t|) ^ n / (Nat.factorial n : ℝ) := by
      have hU_cont : ContinuousOn (fun p : ℝ × E ↦ U p.1 t p.2) S_set := by
        rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
        rintro ⟨⟨r₀, z₀⟩, hr₀, hz₀⟩
        rw [Metric.continuousAt_iff]
        intro ε hε
        set K_lip : ℝ := max 1 K * Real.exp ((a + K * L) * (d - c))
        have hK_lip_pos : 0 < K_lip := by positivity
        obtain ⟨δ₁, hδ₁, hδ₁_bd⟩ := Metric.continuousAt_iff.mp
          (hU.isNonlinearWholeLineEvol.continuous t z₀).continuousAt (ε / 2) (half_pos hε)
        refine ⟨min δ₁ (ε / (2 * K_lip)), lt_min hδ₁ (by positivity), ?_⟩
        rintro ⟨⟨r, z⟩, ⟨hr, _⟩⟩ hdist
        dsimp only at hr
        rw [Subtype.dist_eq, Prod.dist_eq, max_lt_iff] at hdist
        have hr_dist : dist r r₀ < δ₁ := hdist.1.trans_le (min_le_left _ _)
        have hz_dist : ‖z - z₀‖ < ε / (2 * K_lip) := by
          simpa [dist_eq_norm] using hdist.2.trans_le (min_le_right _ _)
        have hrt : |r - t| ≤ d - c :=
          abs_sub_le_iff.mpr ⟨by linarith [hr.2, ht.1], by linarith [hr.1, ht.2]⟩
        have hK_le_lip : K * Real.exp ((a + K * L) * |r - t|) ≤ K_lip :=
          mul_le_mul (le_max_right 1 K)
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrt (by positivity)))
            (Real.exp_pos _).le (by positivity)
        have h1 : ‖U r t z - U r t z₀‖ ≤ K_lip * ‖z - z₀‖ :=
          (flatConjMildFlow_lipschitz hK hbound hL_nn hg_lip hU r t z z₀).trans
            (mul_le_mul_of_nonneg_right hK_le_lip (norm_nonneg _))
        have h2 : ‖U r t z₀ - U r₀ t z₀‖ < ε / 2 := by
          simpa [dist_eq_norm] using hδ₁_bd hr_dist
        calc dist (U r t z) (U r₀ t z₀)
            = ‖U r t z - U r₀ t z₀‖ := dist_eq_norm _ _
          _ ≤ ‖U r t z - U r t z₀‖ + ‖U r t z₀ - U r₀ t z₀‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ < K_lip * (ε / (2 * K_lip)) + ε / 2 :=
              add_lt_add_of_le_of_lt (h1.trans (mul_lt_mul_of_pos_left hz_dist hK_lip_pos).le) h2
          _ = ε := by field_simp [hK_lip_pos.ne']; ring
      obtain ⟨C₀', hC₀'⟩ := hS_compact.exists_bound_of_continuousOn ((hU_cont_all 0).sub hU_cont)
      set C₀ : ℝ := max C₀' 0
      refine ⟨C₀, le_max_right _ _, fun n ↦ ?_⟩
      induction n with
      | zero =>
        intro p hp
        simpa only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, Pi.sub_apply]
          using (hC₀' p hp).trans (le_max_left C₀' 0)
      | succ n ihn =>
        rintro ⟨r, z⟩ ⟨hr, hz⟩
        dsimp only at hr hz ⊢
        obtain ⟨hint_n, heq_n⟩ := (anchoredParamPicard_flow_iter_rep hT hK ha hbound hm1 hg_meas
          hg_diff_m hMg hL_nn hg_bd0 hg_bd_m hcd ht n).2.2.2.1 r hr z
        have heq_n' : U_n (n + 1) r z = T r t z + ∫ q in t..r, T r q (g q (U_n n q z)) := heq_n
        have heq_U : U r t z = T r t z + ∫ q in t..r, T r q (g q (U q t z)) := by
          simpa [hU.isNonlinearWholeLineEvol.diag] using hU.eq_add_intervalIntegral r t z
        rw [heq_n', heq_U, add_sub_add_left_eq_sub,
          ← intervalIntegral.integral_sub hint_n (hU.intervalIntegrable r t z)]
        set MT : ℝ := K * Real.exp (a * (d - c))
        set Λ : ℝ := MT * L
        have hMT_nn : 0 ≤ MT := by positivity
        have hΛ_nn : 0 ≤ Λ := by positivity
        have hsub_tr : uIcc t r ⊆ Icc c d := flatConj_uIcc_subset_Icc hcd ht hr
        have hae : ∀ᵐ q ∂volume.restrict (Ι t r),
            ‖T r q (g q (U_n n q z)) - T r q (g q (U q t z))‖ ≤
              Λ * (C₀ * (Λ * |q - t|) ^ n / (Nat.factorial n : ℝ)) := by
          rw [ae_restrict_iff' measurableSet_uIoc]
          filter_upwards [hg_lip] with q hq_lip hq_mem
          have hq_cd : q ∈ Icc c d := hsub_tr (uIoc_subset_uIcc hq_mem)
          have hrq : |r - q| ≤ d - c :=
            abs_sub_le_iff.mpr ⟨by linarith [hr.2, hq_cd.1], by linarith [hr.1, hq_cd.2]⟩
          have hTrq : ‖T r q‖ ≤ MT := (hbound r q).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrq ha)) hK)
          rw [← map_sub]
          calc ‖T r q (g q (U_n n q z) - g q (U q t z))‖
              ≤ ‖T r q‖ * ‖g q (U_n n q z) - g q (U q t z)‖ := (T r q).le_opNorm _
            _ ≤ MT * (L * ‖U_n n q z - U q t z‖) :=
                mul_le_mul hTrq (hq_lip _ _) (norm_nonneg _) hMT_nn
            _ ≤ MT * (L * (C₀ * (Λ * |q - t|) ^ n / (Nat.factorial n : ℝ))) := by
                gcongr
                exact ihn (q, z) ⟨hq_cd, hz⟩
            _ = Λ * (C₀ * (Λ * |q - t|) ^ n / (Nat.factorial n : ℝ)) := by ring
        have hmaj_int : IntervalIntegrable
            (fun q ↦ Λ * (C₀ * (Λ * |q - t|) ^ n / (Nat.factorial n : ℝ))) volume t r :=
          Continuous.intervalIntegrable (by fun_prop) _ _
        refine (intervalIntegral.norm_integral_le_abs_of_norm_le hae hmaj_int).trans ?_
        rcases le_total t r with htr | hrt
        · have hnn : 0 ≤ ∫ q in t..r, Λ * (C₀ * (Λ * |q - t|) ^ n / (Nat.factorial n : ℝ)) :=
            intervalIntegral.integral_nonneg htr fun _ _ ↦ by positivity
          rw [abs_of_nonneg hnn]
          have hcongr : ∫ q in t..r, Λ * (C₀ * (Λ * |q - t|) ^ n / (Nat.factorial n : ℝ)) =
              C₀ * Λ ^ (n + 1) / (Nat.factorial n : ℝ) * ∫ q in t..r, (q - t) ^ n := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun q hq ↦ ?_
            rw [uIcc_of_le htr] at hq
            rw [abs_of_nonneg (sub_nonneg.mpr hq.1), mul_pow, pow_succ]
            ring
          rw [hcongr, intervalIntegral.integral_comp_sub_right (fun q ↦ q ^ n), integral_pow,
            sub_self, zero_pow n.succ_ne_zero, sub_zero, abs_of_nonneg (sub_nonneg.mpr htr),
            Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
          refine le_of_eq ?_
          rw [mul_pow Λ (r - t) (n + 1)]
          field_simp
        · have hsym : ∫ q in t..r, Λ * (C₀ * (Λ * |q - t|) ^ n / (Nat.factorial n : ℝ)) =
              - ∫ q in r..t, Λ * (C₀ * (Λ * |q - t|) ^ n / (Nat.factorial n : ℝ)) :=
            intervalIntegral.integral_symm r t
          have hnn : 0 ≤ ∫ q in r..t, Λ * (C₀ * (Λ * |q - t|) ^ n / (Nat.factorial n : ℝ)) :=
            intervalIntegral.integral_nonneg hrt fun _ _ ↦ by positivity
          rw [hsym, abs_neg, abs_of_nonneg hnn]
          have hcongr : ∫ q in r..t, Λ * (C₀ * (Λ * |q - t|) ^ n / (Nat.factorial n : ℝ)) =
              C₀ * Λ ^ (n + 1) / (Nat.factorial n : ℝ) * ∫ q in r..t, (t - q) ^ n := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun q hq ↦ ?_
            rw [uIcc_of_le hrt] at hq
            rw [abs_of_nonpos (sub_nonpos.mpr hq.2), neg_sub, mul_pow, pow_succ]
            ring
          rw [hcongr, intervalIntegral.integral_comp_sub_left (fun q ↦ q ^ n), integral_pow,
            sub_self, zero_pow n.succ_ne_zero, sub_zero, abs_of_nonpos (sub_nonpos.mpr hrt),
            neg_sub, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
          refine le_of_eq ?_
          rw [mul_pow Λ (t - r) (n + 1)]
          field_simp
    obtain ⟨C₀, hC₀_nn, hU0_bd⟩ := hU0_tend
    have he_nn : ∀ j n, 0 ≤ e j n := fun j n ↦ by
      refine Real.sSup_nonneg ?_
      rintro _ ⟨p, _, rfl⟩
      exact mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
    have he_norm0 : ∀ n : ℕ, ∀ r : ℝ, ∀ z : E,
        ‖iteratedFDeriv ℝ 0 (U_n (n + 1) r) z - iteratedFDeriv ℝ 0 (U_n n r) z‖ =
          ‖U_n (n + 1) r z - U_n n r z‖ := by
      intro n r z
      rw [← (continuousMultilinearCurryFin0 ℝ E E).norm_map, map_sub]
      simp [iteratedFDeriv_zero_eq_comp]
    have he_bd_above : ∀ j ≤ m, ∀ n, BddAbove
        ((fun p : ℝ × E ↦ Real.exp (-μ * |p.1 - t|) *
          ‖iteratedFDeriv ℝ j (U_n (n + 1) p.1) p.2 - iteratedFDeriv ℝ j (U_n n p.1) p.2‖) ''
            S_set) := by
      intro j hj n
      set Λ : ℝ := K * Real.exp (a * (d - c)) * L
      have hΛ_nn : 0 ≤ Λ := by positivity
      rcases eq_or_ne j 0 with rfl | hj0
      · refine ⟨C₀ * (Λ * (d - c)) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) +
            C₀ * (Λ * (d - c)) ^ n / (Nat.factorial n : ℝ), ?_⟩
        rintro _ ⟨p, hp, rfl⟩
        have hp_dist : |p.1 - t| ≤ d - c :=
          abs_sub_le_iff.mpr ⟨by linarith [hp.1.2, ht.1], by linarith [hp.1.1, ht.2]⟩
        have h1 : ‖U_n (n + 1) p.1 p.2 - U p.1 t p.2‖ ≤
            C₀ * (Λ * (d - c)) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) :=
          (hU0_bd (n + 1) p hp).trans (by gcongr)
        have h2 : ‖U_n n p.1 p.2 - U p.1 t p.2‖ ≤
            C₀ * (Λ * (d - c)) ^ n / (Nat.factorial n : ℝ) :=
          (hU0_bd n p hp).trans (by gcongr)
        have hexp_le1 : Real.exp (-μ * |p.1 - t|) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _))
        refine (mul_le_of_le_one_left (norm_nonneg _) hexp_le1).trans ?_
        rw [he_norm0]
        exact (norm_sub_le_norm_sub_add_norm_sub _ (U p.1 t p.2) _).trans (by
          rw [norm_sub_rev (U p.1 t p.2)]
          exact add_le_add h1 h2)
      · refine ⟨2 * C_bd j * Real.exp (j * (a + K + 1) * (d - c)), ?_⟩
        rintro _ ⟨p, hp, rfl⟩
        have hp_dist : |p.1 - t| ≤ d - c :=
          abs_sub_le_iff.mpr ⟨by linarith [hp.1.2, ht.1], by linarith [hp.1.1, ht.2]⟩
        have hexp_le1 : Real.exp (-μ * |p.1 - t|) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _))
        have h1 := hC_bd hcd ht (n + 1) p.1 hp.1 j (Nat.pos_of_ne_zero hj0) hj p.2
        have h2 := hC_bd hcd ht n p.1 hp.1 j (Nat.pos_of_ne_zero hj0) hj p.2
        have hexp_j : Real.exp (j * (a + K + 1) * |p.1 - t|) ≤
            Real.exp (j * (a + K + 1) * (d - c)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp_dist (by positivity))
        refine (mul_le_of_le_one_left (norm_nonneg _) hexp_le1).trans ?_
        calc ‖iteratedFDeriv ℝ j (U_n (n + 1) p.1) p.2 - iteratedFDeriv ℝ j (U_n n p.1) p.2‖
            ≤ ‖iteratedFDeriv ℝ j (U_n (n + 1) p.1) p.2‖ +
                ‖iteratedFDeriv ℝ j (U_n n p.1) p.2‖ := norm_sub_le _ _
          _ ≤ C_bd j * Real.exp (j * (a + K + 1) * (d - c)) +
                C_bd j * Real.exp (j * (a + K + 1) * (d - c)) :=
              add_le_add (h1.trans (mul_le_mul_of_nonneg_left hexp_j (hC_bd_nn j)))
                (h2.trans (mul_le_mul_of_nonneg_left hexp_j (hC_bd_nn j)))
          _ = 2 * C_bd j * Real.exp (j * (a + K + 1) * (d - c)) := by ring
    have he_apply_le : ∀ j ≤ m, ∀ n : ℕ, ∀ p ∈ S_set,
        ‖iteratedFDeriv ℝ j (U_n (n + 1) p.1) p.2 - iteratedFDeriv ℝ j (U_n n p.1) p.2‖ ≤
          Real.exp (μ * |p.1 - t|) * e j n := by
      intro j hj n p hp
      have hsup : Real.exp (-μ * |p.1 - t|) *
          ‖iteratedFDeriv ℝ j (U_n (n + 1) p.1) p.2 - iteratedFDeriv ℝ j (U_n n p.1) p.2‖ ≤
          e j n :=
        le_csSup (he_bd_above j hj n) (mem_image_of_mem _ hp)
      have hmul := mul_le_mul_of_nonneg_left hsup (Real.exp_pos (μ * |p.1 - t|)).le
      have hexp_cancel : Real.exp (μ * |p.1 - t|) * Real.exp (-μ * |p.1 - t|) = 1 := by
        rw [← Real.exp_add]
        have : μ * |p.1 - t| + -μ * |p.1 - t| = 0 := by ring
        rw [this, Real.exp_zero]
      rwa [← mul_assoc, hexp_cancel, one_mul] at hmul
    let B_unif : ℝ := 1 + ∑ i ∈ Finset.Ico 1 (m + 1),
      C_bd i * Real.exp ((i : ℝ) * (a + K + 1) * (d - c))
    have hB_unif_ge1 : 1 ≤ B_unif := by
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.Ico 1 (m + 1),
          C_bd i * Real.exp ((i : ℝ) * (a + K + 1) * (d - c)) :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hC_bd_nn i) (Real.exp_pos _).le
      dsimp only [B_unif]
      linarith
    have hU_unif_bd : ∀ n : ℕ, ∀ q ∈ Icc c d, ∀ i, 1 ≤ i → i ≤ m → ∀ z : E,
        ‖iteratedFDeriv ℝ i (U_n n q) z‖ ≤ B_unif := by
      intro n q hq i hi1 him z
      have h1 := hC_bd hcd ht n q hq i hi1 him z
      have hqt : |q - t| ≤ d - c :=
        abs_sub_le_iff.mpr ⟨by linarith [hq.2, ht.1], by linarith [hq.1, ht.2]⟩
      have hexp : Real.exp ((i : ℝ) * (a + K + 1) * |q - t|) ≤
          Real.exp ((i : ℝ) * (a + K + 1) * (d - c)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hqt (by positivity))
      have hsingle : C_bd i * Real.exp ((i : ℝ) * (a + K + 1) * (d - c)) ≤
          ∑ l ∈ Finset.Ico 1 (m + 1), C_bd l * Real.exp ((l : ℝ) * (a + K + 1) * (d - c)) :=
        Finset.single_le_sum (f := fun l : ℕ ↦
            C_bd l * Real.exp ((l : ℝ) * (a + K + 1) * (d - c)))
          (fun l _ ↦ mul_nonneg (hC_bd_nn l) (Real.exp_pos _).le)
          (Finset.mem_Ico.mpr ⟨hi1, Nat.lt_succ_of_le him⟩)
      exact (h1.trans (mul_le_mul_of_nonneg_left hexp (hC_bd_nn i))).trans
        (hsingle.trans (by dsimp only [B_unif]; linarith))
    have he_summable : ∀ j : ℕ, j ≤ m → Summable (e j) := by
      intro j
      induction j using Nat.strong_induction_on with
      | ind j ih =>
        intro hjm
        rcases eq_or_ne j 0 with rfl | hj0
        · set Λ : ℝ := K * Real.exp (a * (d - c)) * L
          have hΛ_nn : 0 ≤ Λ := by positivity
          have he0_le : ∀ n : ℕ, e 0 n ≤
              C₀ * (Λ * (d - c)) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) +
                C₀ * (Λ * (d - c)) ^ n / (Nat.factorial n : ℝ) := by
            intro n
            refine csSup_le (hS_ne.image _) ?_
            rintro _ ⟨p, hp, rfl⟩
            have hp_dist : |p.1 - t| ≤ d - c :=
              abs_sub_le_iff.mpr ⟨by linarith [hp.1.2, ht.1], by linarith [hp.1.1, ht.2]⟩
            have h1 : ‖U_n (n + 1) p.1 p.2 - U p.1 t p.2‖ ≤
                C₀ * (Λ * (d - c)) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) :=
              (hU0_bd (n + 1) p hp).trans (by gcongr)
            have h2 : ‖U_n n p.1 p.2 - U p.1 t p.2‖ ≤
                C₀ * (Λ * (d - c)) ^ n / (Nat.factorial n : ℝ) :=
              (hU0_bd n p hp).trans (by gcongr)
            have hexp_le1 : Real.exp (-μ * |p.1 - t|) ≤ 1 :=
              Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _))
            refine (mul_le_of_le_one_left (norm_nonneg _) hexp_le1).trans ?_
            rw [he_norm0]
            exact (norm_sub_le_norm_sub_add_norm_sub _ (U p.1 t p.2) _).trans (by
              rw [norm_sub_rev (U p.1 t p.2)]
              exact add_le_add h1 h2)
          have hsum_fac : Summable (fun n : ℕ ↦
              C₀ * (Λ * (d - c)) ^ n / (Nat.factorial n : ℝ)) := by
            simpa only [mul_div_assoc] using
              (Real.summable_pow_div_factorial (Λ * (d - c))).mul_left C₀
          have hsum_rhs : Summable (fun n : ℕ ↦
              C₀ * (Λ * (d - c)) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) +
                C₀ * (Λ * (d - c)) ^ n / (Nat.factorial n : ℝ)) :=
            ((summable_nat_add_iff 1).mpr hsum_fac).add hsum_fac
          exact hsum_rhs.of_nonneg_of_le (he_nn 0) he0_le
        · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
          have hih_sum : ∀ i < j, Summable (e i) := fun i hi ↦ ih i hi (hi.le.trans hjm)
          let C_δ : ℝ := (Finset.univ (α := OrderedFinpartition j)).card *
            (M_g * B_unif ^ j + M_g * j * B_unif ^ (j - 1))
          have hCδ_nn : 0 ≤ C_δ := by positivity
          let δ : ℕ → ℝ := fun n ↦
            K * C_δ * (e 0 n + ∑ l ∈ Finset.Ico 1 j, e l n)
          have hδ_nn : ∀ n, 0 ≤ δ n := fun n ↦
            mul_nonneg (mul_nonneg hK hCδ_nn)
              (add_nonneg (he_nn 0 n) (Finset.sum_nonneg fun l _ ↦ he_nn l n))
          have hδ_sum : Summable δ := by
            have h0 : Summable (e 0) := hih_sum 0 hj1
            have hs : Summable (fun n ↦ ∑ l ∈ Finset.Ico 1 j, e l n) :=
              summable_sum fun l hl ↦ hih_sum l (Finset.mem_Ico.mp hl).2
            exact (h0.add hs).mul_left (K * C_δ)
          refine flatConj_summable_of_le_half_add (he_nn j) hδ_nn (fun n ↦ ?_) hδ_sum
          refine csSup_le (hS_ne.image _) ?_
          rintro _ ⟨⟨r, z⟩, ⟨hr, hz⟩, rfl⟩
          dsimp only at hr hz ⊢
          obtain ⟨hU1_cd, -, -, -, hU1_rep⟩ := anchoredParamPicard_flow_iter_rep hT hK ha hbound
            hm1 hg_meas hg_diff_m hMg hL_nn hg_bd0 hg_bd_m hcd ht (n + 1)
          obtain ⟨hU0_cd, -, -, -, hU0_rep⟩ := anchoredParamPicard_flow_iter_rep hT hK ha hbound
            hm1 hg_meas hg_diff_m hMg hL_nn hg_bd0 hg_bd_m hcd ht n
          obtain ⟨hint1, heq1⟩ := hU1_rep r hr j hj1 hjm z
          obtain ⟨hint0, heq0⟩ := hU0_rep r hr j hj1 hjm z
          rw [heq1, heq0, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hint1 hint0]
          have hsub_tr : Ι t r ⊆ Icc c d := flatConj_uIoc_subset_Icc hcd ht hr
          set err_n : ℝ := e j n + C_δ * (e 0 n + ∑ l ∈ Finset.Ico 1 j, e l n)
          have herr_nn : 0 ≤ err_n :=
            add_nonneg (he_nn j n) (mul_nonneg hCδ_nn
              (add_nonneg (he_nn 0 n) (Finset.sum_nonneg fun l _ ↦ he_nn l n)))
          have hae : ∀ᵐ q ∂volume.restrict (Ι t r),
              ‖(T r q).compContinuousMultilinearMap
                  (iteratedFDeriv ℝ j (fun y ↦ g q (U_n (n + 1) q y)) z) -
                (T r q).compContinuousMultilinearMap
                  (iteratedFDeriv ℝ j (fun y ↦ g q (U_n n q y)) z)‖ ≤
                K * err_n * Real.exp (μ * |r - t|) * Real.exp (-(μ - a) * |r - q|) := by
            rw [ae_restrict_iff' measurableSet_uIoc]
            filter_upwards [hg_diff, hg_lip1, hg_bd] with q hq_diff hq_lip hq_bd hq_mem
            have hq_cd : q ∈ Icc c d := hsub_tr hq_mem
            have hq_diff_m : ContDiff ℝ (m : ℕ∞) (g q) := hq_diff.of_le (mod_cast Nat.le_succ m)
            have hcomp1 : iteratedFDeriv ℝ j (fun y ↦ g q (U_n (n + 1) q y)) z =
                ∑ p : OrderedFinpartition j,
                  p.compAlongOrderedFinpartition
                    (iteratedFDeriv ℝ p.length (g q) (U_n (n + 1) q z))
                    (fun i ↦ iteratedFDeriv ℝ (p.partSize i) (U_n (n + 1) q) z) :=
              iteratedFDeriv_comp (hq_diff_m.contDiffAt.of_le (mod_cast hjm))
                ((hU1_cd q hq_cd).contDiffAt.of_le (mod_cast hjm)) le_rfl
            have hcomp0 : iteratedFDeriv ℝ j (fun y ↦ g q (U_n n q y)) z =
                ∑ p : OrderedFinpartition j,
                  p.compAlongOrderedFinpartition
                    (iteratedFDeriv ℝ p.length (g q) (U_n n q z))
                    (fun i ↦ iteratedFDeriv ℝ (p.partSize i) (U_n n q) z) :=
              iteratedFDeriv_comp (hq_diff_m.contDiffAt.of_le (mod_cast hjm))
                ((hU0_cd q hq_cd).contDiffAt.of_le (mod_cast hjm)) le_rfl
            have hterm_bd : ∀ p : OrderedFinpartition j,
                ‖p.compAlongOrderedFinpartition
                    (iteratedFDeriv ℝ p.length (g q) (U_n (n + 1) q z))
                    (fun i ↦ iteratedFDeriv ℝ (p.partSize i) (U_n (n + 1) q) z) -
                  p.compAlongOrderedFinpartition
                    (iteratedFDeriv ℝ p.length (g q) (U_n n q z))
                    (fun i ↦ iteratedFDeriv ℝ (p.partSize i) (U_n n q) z)‖ ≤
                  ((if p.length = 1 then e j n else 0) +
                    (M_g * B_unif ^ j + M_g * j * B_unif ^ (j - 1)) *
                      (e 0 n + ∑ l ∈ Finset.Ico 1 j, e l n)) * Real.exp (μ * |q - t|) := by
              intro p
              let f₁ := iteratedFDeriv ℝ p.length (g q) (U_n (n + 1) q z)
              let f₂ := iteratedFDeriv ℝ p.length (g q) (U_n n q z)
              let g₁ : ∀ i : Fin p.length, E [×p.partSize i]→L[ℝ] E :=
                fun i ↦ iteratedFDeriv ℝ (p.partSize i) (U_n (n + 1) q) z
              let g₂ : ∀ i : Fin p.length, E [×p.partSize i]→L[ℝ] E :=
                fun i ↦ iteratedFDeriv ℝ (p.partSize i) (U_n n q) z
              have htel := p.norm_compAlongOrderedFinpartition_sub_compAlongOrderedFinpartition_le
                f₁ f₂ g₁ g₂
              have hf_sub : ‖f₁ - f₂‖ ≤
                  M_g * Real.exp (μ * |q - t|) * e 0 n := by
                have h_lip_len := flatConj_norm_iteratedFDeriv_sub_le_of_succ_le
                  (hq_diff.of_le (by exact_mod_cast Nat.succ_le_succ (p.length_le.trans hjm)))
                  (fun y ↦ hq_bd (p.length + 1) (by omega)
                    (Nat.succ_le_succ (p.length_le.trans hjm)) y)
                  (U_n (n + 1) q z) (U_n n q z)
                have h0 := he_apply_le 0 (Nat.zero_le m) n (q, z) ⟨hq_cd, hz⟩
                rw [he_norm0] at h0
                exact h_lip_len.trans (by
                  calc M_g * ‖U_n (n + 1) q z - U_n n q z‖
                      ≤ M_g * (Real.exp (μ * |q - t|) * e 0 n) :=
                          mul_le_mul_of_nonneg_left h0 hMg
                    _ = M_g * Real.exp (μ * |q - t|) * e 0 n := by ring)
              have hg2_prod : ∏ i : Fin p.length, ‖g₂ i‖ ≤ B_unif ^ j := by
                calc ∏ i : Fin p.length, ‖g₂ i‖
                    ≤ ∏ _i : Fin p.length, B_unif := by
                      gcongr with i
                      exact hU_unif_bd n q hq_cd (p.partSize i) (p.partSize_pos i)
                        ((p.partSize_le i).trans hjm) z
                  _ = B_unif ^ p.length := by simp
                  _ ≤ B_unif ^ j := pow_le_pow_right₀ hB_unif_ge1 p.length_le
              have hpiece2 : ‖f₁ - f₂‖ * ∏ i : Fin p.length, ‖g₂ i‖ ≤
                  M_g * B_unif ^ j * (e 0 n + ∑ l ∈ Finset.Ico 1 j, e l n) *
                    Real.exp (μ * |q - t|) := by
                calc ‖f₁ - f₂‖ * ∏ i : Fin p.length, ‖g₂ i‖
                    ≤ (M_g * Real.exp (μ * |q - t|) * e 0 n) * B_unif ^ j :=
                        mul_le_mul hf_sub hg2_prod (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
                          (mul_nonneg (mul_nonneg hMg (Real.exp_pos _).le) (he_nn 0 n))
                  _ ≤ M_g * B_unif ^ j * (e 0 n + ∑ l ∈ Finset.Ico 1 j, e l n) *
                        Real.exp (μ * |q - t|) := by
                        have hsum_nn : 0 ≤ ∑ l ∈ Finset.Ico 1 j, e l n :=
                          Finset.sum_nonneg fun l _ ↦ he_nn l n
                        have h1 : e 0 n ≤ e 0 n + ∑ l ∈ Finset.Ico 1 j, e l n := by linarith
                        have h2 : 0 ≤ M_g * B_unif ^ j * Real.exp (μ * |q - t|) := by positivity
                        nlinarith
              have hg_max : max ‖g₁‖ ‖g₂‖ ≤ B_unif := by
                refine max_le ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦
                    hU_unif_bd (n + 1) q hq_cd (p.partSize i) (p.partSize_pos i)
                      ((p.partSize_le i).trans hjm) z)
                  ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦
                    hU_unif_bd n q hq_cd (p.partSize i) (p.partSize_pos i)
                      ((p.partSize_le i).trans hjm) z)
              rcases eq_or_ne p.length 1 with hlen1 | hlen_ne
              · simp only [hlen1, ↓reduceIte]
                have hf1 : ‖f₁‖ ≤ 1 := by
                  dsimp only [f₁]
                  rw [hlen1]
                  exact (hq_lip (U_n (n + 1) q z)).trans hL_le
                have hpow0 : max ‖g₁‖ ‖g₂‖ ^ (p.length - 1) = 1 := by simp [hlen1]
                have hps0 : p.partSize ⟨0, by omega⟩ = j := by
                  have hsum := orderedFinpartition_sum_partSize p
                  rcases p with ⟨len, ps, _, _, _, _, _, _⟩
                  dsimp only at hlen1 hsum ⊢; subst hlen1
                  rwa [Fin.sum_univ_one] at hsum
                have hg_sub : ‖g₁ - g₂‖ ≤ Real.exp (μ * |q - t|) * e j n := by
                  refine (pi_norm_le_iff_of_nonneg
                    (mul_nonneg (Real.exp_pos _).le (he_nn j n))).mpr fun i ↦ ?_
                  have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
                  subst hi0
                  change ‖iteratedFDeriv ℝ (p.partSize ⟨0, _⟩) (U_n (n + 1) q) z -
                      iteratedFDeriv ℝ (p.partSize ⟨0, _⟩) (U_n n q) z‖ ≤
                    Real.exp (μ * |q - t|) * e j n
                  rw [hps0]
                  exact he_apply_le j hjm n (q, z) ⟨hq_cd, hz⟩
                have hplen1 : (p.length : ℝ) = 1 := by exact_mod_cast hlen1
                have hpiece1 : ‖f₁‖ * (p.length : ℝ) * max ‖g₁‖ ‖g₂‖ ^ (p.length - 1) *
                      ‖g₁ - g₂‖ ≤ e j n * Real.exp (μ * |q - t|) := by
                  calc ‖f₁‖ * (p.length : ℝ) * max ‖g₁‖ ‖g₂‖ ^ (p.length - 1) * ‖g₁ - g₂‖
                      = ‖f₁‖ * 1 * 1 * ‖g₁ - g₂‖ := by rw [hplen1, hpow0]
                    _ ≤ 1 * 1 * 1 * (Real.exp (μ * |q - t|) * e j n) := by
                        gcongr
                    _ = e j n * Real.exp (μ * |q - t|) := by ring
                refine htel.trans ((add_le_add hpiece1 hpiece2).trans ?_)
                rw [← add_mul]
                refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
                have : 0 ≤ M_g * ↑j * B_unif ^ (j - 1) *
                    (e 0 n + ∑ l ∈ Finset.Ico 1 j, e l n) :=
                  mul_nonneg (by positivity)
                    (add_nonneg (he_nn 0 n) (Finset.sum_nonneg fun l _ ↦ he_nn l n))
                linarith
              · have hlen2 : 2 ≤ p.length := by have := p.length_pos hj1; omega
                simp only [hlen_ne, ↓reduceIte, zero_add]
                have hf1 : ‖f₁‖ ≤ M_g :=
                  hq_bd p.length (p.length_pos hj1) (p.length_le.trans (hjm.trans (Nat.le_succ m)))
                    (U_n (n + 1) q z)
                have hpow_le : max ‖g₁‖ ‖g₂‖ ^ (p.length - 1) ≤ B_unif ^ (j - 1) := by
                  calc max ‖g₁‖ ‖g₂‖ ^ (p.length - 1)
                      ≤ B_unif ^ (p.length - 1) :=
                          pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) hg_max _
                    _ ≤ B_unif ^ (j - 1) :=
                          pow_le_pow_right₀ hB_unif_ge1 (Nat.sub_le_sub_right p.length_le 1)
                have hg_sub : ‖g₁ - g₂‖ ≤
                    Real.exp (μ * |q - t|) * (e 0 n + ∑ l ∈ Finset.Ico 1 j, e l n) := by
                  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Real.exp_pos _).le
                    (add_nonneg (he_nn 0 n) (Finset.sum_nonneg fun l _ ↦ he_nn l n)))).mpr
                    fun i ↦ ?_
                  have hlt : p.partSize i < j :=
                    orderedFinpartition_partSize_lt_of_two_le_length hlen2 i
                  have h_each := he_apply_le (p.partSize i) (hlt.le.trans hjm) n (q, z) ⟨hq_cd, hz⟩
                  have h_sum_le : e (p.partSize i) n ≤ e 0 n + ∑ l ∈ Finset.Ico 1 j, e l n := by
                    have hmem : p.partSize i ∈ Finset.Ico 1 j :=
                      Finset.mem_Ico.mpr ⟨p.partSize_pos i, hlt⟩
                    have hle := Finset.single_le_sum (fun l _ ↦ he_nn l n) hmem
                    linarith [he_nn 0 n]
                  exact h_each.trans (mul_le_mul_of_nonneg_left h_sum_le (Real.exp_pos _).le)
                have hpiece1 : ‖f₁‖ * (p.length : ℝ) * max ‖g₁‖ ‖g₂‖ ^ (p.length - 1) *
                      ‖g₁ - g₂‖ ≤
                    M_g * j * B_unif ^ (j - 1) * (e 0 n + ∑ l ∈ Finset.Ico 1 j, e l n) *
                      Real.exp (μ * |q - t|) := by
                  have hlen_r : (p.length : ℝ) ≤ (j : ℝ) := by exact_mod_cast p.length_le
                  calc ‖f₁‖ * (p.length : ℝ) * max ‖g₁‖ ‖g₂‖ ^ (p.length - 1) * ‖g₁ - g₂‖
                      ≤ M_g * (j : ℝ) * B_unif ^ (j - 1) *
                          (Real.exp (μ * |q - t|) * (e 0 n + ∑ l ∈ Finset.Ico 1 j, e l n)) := by
                          gcongr
                    _ = M_g * j * B_unif ^ (j - 1) * (e 0 n + ∑ l ∈ Finset.Ico 1 j, e l n) *
                          Real.exp (μ * |q - t|) := by ring
                refine htel.trans ((add_le_add hpiece1 hpiece2).trans ?_)
                rw [← add_mul]
                refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
                linarith
            have hdiff_bd : ‖iteratedFDeriv ℝ j (fun y ↦ g q (U_n (n + 1) q y)) z -
                  iteratedFDeriv ℝ j (fun y ↦ g q (U_n n q y)) z‖ ≤
                err_n * Real.exp (μ * |q - t|) := by
              rw [hcomp1, hcomp0, ← Finset.sum_sub_distrib]
              refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun p _ ↦ hterm_bd p).trans ?_)
              rw [← Finset.sum_mul]
              refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
              have hcard : (Finset.univ.filter fun p : OrderedFinpartition j ↦ p.length = 1).card ≤
                  1 :=
                Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦
                  orderedFinpartition_subsingleton_length_eq_one
                    (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hp₂).2
              have hfirst : ∑ p : OrderedFinpartition j, (if p.length = 1 then e j n else 0) ≤
                  e j n := by
                calc ∑ p : OrderedFinpartition j, (if p.length = 1 then e j n else 0)
                    = (Finset.univ.filter fun p : OrderedFinpartition j ↦
                        p.length = 1).card • e j n := by
                        simp [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
                  _ ≤ 1 • e j n := nsmul_le_nsmul_left (he_nn j n) hcard
                  _ = e j n := one_nsmul _
              have hsecond : (Finset.univ (α := OrderedFinpartition j)).card *
                    ((M_g * B_unif ^ j + M_g * j * B_unif ^ (j - 1)) *
                      (e 0 n + ∑ l ∈ Finset.Ico 1 j, e l n)) =
                  C_δ * (e 0 n + ∑ l ∈ Finset.Ico 1 j, e l n) := by
                dsimp only [C_δ]; ring
              linarith
            have htri : |r - q| + |q - t| = |r - t| :=
              flatConj_abs_sub_add_abs_sub_of_mem_uIcc (uIoc_subset_uIcc hq_mem)
            have hexp_eq : Real.exp (a * |r - q|) * Real.exp (μ * |q - t|) =
                Real.exp (μ * |r - t|) * Real.exp (-(μ - a) * |r - q|) := by
              rw [← Real.exp_add, ← Real.exp_add]
              congr 1
              linear_combination μ * htri
            let compL := ContinuousLinearMap.compContinuousMultilinearMapL ℝ
              (fun _ : Fin j ↦ E) E E
            change ‖compL (T r q) (iteratedFDeriv ℝ j (fun y ↦ g q (U_n (n + 1) q y)) z) -
              compL (T r q) (iteratedFDeriv ℝ j (fun y ↦ g q (U_n n q y)) z)‖ ≤ _
            rw [← map_sub]
            calc ‖(T r q).compContinuousMultilinearMap
                  (iteratedFDeriv ℝ j (fun y ↦ g q (U_n (n + 1) q y)) z -
                    iteratedFDeriv ℝ j (fun y ↦ g q (U_n n q y)) z)‖
                ≤ ‖T r q‖ * ‖iteratedFDeriv ℝ j (fun y ↦ g q (U_n (n + 1) q y)) z -
                    iteratedFDeriv ℝ j (fun y ↦ g q (U_n n q y)) z‖ :=
                    (T r q).norm_compContinuousMultilinearMap_le _
              _ ≤ (K * Real.exp (a * |r - q|)) * (err_n * Real.exp (μ * |q - t|)) :=
                    mul_le_mul (hbound r q) hdiff_bd (norm_nonneg _) (by positivity)
              _ = K * err_n * (Real.exp (a * |r - q|) * Real.exp (μ * |q - t|)) := by ring
              _ = K * err_n * Real.exp (μ * |r - t|) * Real.exp (-(μ - a) * |r - q|) := by
                    rw [hexp_eq]; ring
          have hmaj_int : IntervalIntegrable
              (fun q ↦ K * err_n * Real.exp (μ * |r - t|) * Real.exp (-(μ - a) * |r - q|))
              volume t r :=
            Continuous.intervalIntegrable (by fun_prop) _ _
          have hint_bd : ‖∫ q in t..r, ((T r q).compContinuousMultilinearMap
                  (iteratedFDeriv ℝ j (fun y ↦ g q (U_n (n + 1) q y)) z) -
                (T r q).compContinuousMultilinearMap
                  (iteratedFDeriv ℝ j (fun y ↦ g q (U_n n q y)) z))‖ ≤
              Real.exp (μ * |r - t|) * ((1 / 2 : ℝ) * e j n + δ n) := by
            refine (intervalIntegral.norm_integral_le_abs_of_norm_le hae hmaj_int).trans ?_
            rw [intervalIntegral.integral_const_mul, abs_mul,
              abs_of_nonneg (by positivity : 0 ≤ K * err_n * Real.exp (μ * |r - t|))]
            have h_exp_int := flatConj_abs_integral_exp_neg_mul_abs_le hμ_a_pos t r
            calc K * err_n * Real.exp (μ * |r - t|) * |∫ q in t..r, Real.exp (-(μ - a) * |r - q|)|
                ≤ K * err_n * Real.exp (μ * |r - t|) * (1 / (μ - a)) := by gcongr
              _ = Real.exp (μ * |r - t|) * ((K / (μ - a)) * e j n +
                    (K / (μ - a)) * (C_δ * (e 0 n + ∑ l ∈ Finset.Ico 1 j, e l n))) := by
                    dsimp only [err_n]; ring
              _ ≤ Real.exp (μ * |r - t|) * ((1 / 2 : ℝ) * e j n +
                    K * (C_δ * (e 0 n + ∑ l ∈ Finset.Ico 1 j, e l n))) :=
                    mul_le_mul_of_nonneg_left
                      (add_le_add (mul_le_mul_of_nonneg_right hK_half (he_nn j n))
                        (mul_le_mul_of_nonneg_right hK_le
                          (mul_nonneg hCδ_nn (add_nonneg (he_nn 0 n)
                            (Finset.sum_nonneg fun l _ ↦ he_nn l n)))))
                      (Real.exp_pos _).le
              _ = Real.exp (μ * |r - t|) * ((1 / 2 : ℝ) * e j n + δ n) := by
                    dsimp only [δ]; ring
          have hmul := mul_le_mul_of_nonneg_left hint_bd (Real.exp_pos (-μ * |r - t|)).le
          have hexp_cancel : Real.exp (-μ * |r - t|) * Real.exp (μ * |r - t|) = 1 := by
            rw [← Real.exp_add]
            have : -μ * |r - t| + μ * |r - t| = 0 := by ring
            rw [this, Real.exp_zero]
          rwa [← mul_assoc, hexp_cancel, one_mul] at hmul
    have h_unif_conv : ∀ j ≤ m, ∃ Q_j : ℝ × E → E [×j]→L[ℝ] E,
        TendstoUniformlyOn (fun n (p : ℝ × E) ↦ iteratedFDeriv ℝ j (U_n n p.1) p.2) Q_j atTop
          S_set := by
      intro j hj
      set b : ℕ → ℝ := fun n ↦ Real.exp (μ * (d - c)) * e j n
      have hb_sum : Summable b := (he_summable j hj).mul_left (Real.exp (μ * (d - c)))
      have hb_nn : ∀ n, 0 ≤ b n := fun n ↦ mul_nonneg (Real.exp_pos _).le (he_nn j n)
      have hdist_le : ∀ n : ℕ, ∀ p ∈ S_set,
          dist (iteratedFDeriv ℝ j (U_n n p.1) p.2)
               (iteratedFDeriv ℝ j (U_n (n + 1) p.1) p.2) ≤ b n := by
        intro n p hp
        rw [dist_comm, dist_eq_norm]
        have hp_dist : |p.1 - t| ≤ d - c :=
          abs_sub_le_iff.mpr ⟨by linarith [hp.1.2, ht.1], by linarith [hp.1.1, ht.2]⟩
        have hexp_le : Real.exp (μ * |p.1 - t|) ≤ Real.exp (μ * (d - c)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp_dist hμ_pos.le)
        exact (he_apply_le j hj n p hp).trans (mul_le_mul_of_nonneg_right hexp_le (he_nn j n))
      have h_cauchy_pt : ∀ p ∈ S_set, CauchySeq (fun n ↦ iteratedFDeriv ℝ j (U_n n p.1) p.2) :=
        fun p hp ↦ cauchySeq_of_summable_dist
          (hb_sum.of_nonneg_of_le (fun _ ↦ dist_nonneg) fun n ↦ hdist_le n p hp)
      let Q_j : ℝ × E → E [×j]→L[ℝ] E :=
        fun p ↦ limUnder atTop (fun n ↦ iteratedFDeriv ℝ j (U_n n p.1) p.2)
      refine ⟨Q_j, Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
      have htail : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, b (N + k)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun N : ℕ ↦ (∑' k, b k) - ∑ k ∈ Finset.range N, b k) atTop (𝓝 0) := by
          simpa only [sub_self] using
            (tendsto_const_nhds (x := ∑' k, b k)).sub hb_sum.hasSum.tendsto_sum_nat
        refine h1.congr fun N ↦ ?_
        have hsplit := hb_sum.sum_add_tsum_nat_add N
        have hcomm : (∑' k, b (k + N)) = ∑' k, b (N + k) := tsum_congr fun k ↦ by rw [add_comm]
        linarith
      obtain ⟨N, hN⟩ := (htail.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn p hp ↦ ?_⟩
      have h_lim : Tendsto (fun k ↦ iteratedFDeriv ℝ j (U_n k p.1) p.2) atTop (𝓝 (Q_j p)) :=
        (h_cauchy_pt p hp).tendsto_limUnder
      have h_bound_k : ∀ k : ℕ,
          dist (iteratedFDeriv ℝ j (U_n n p.1) p.2)
               (iteratedFDeriv ℝ j (U_n (k + n) p.1) p.2) ≤ ∑' l : ℕ, b (n + l) := by
        intro k
        have hsum_k : dist (iteratedFDeriv ℝ j (U_n n p.1) p.2)
              (iteratedFDeriv ℝ j (U_n (k + n) p.1) p.2) ≤
            ∑ l ∈ Finset.range k, b (n + l) := by
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [Nat.succ_add, Finset.sum_range_succ, show k + n = n + k by omega]
            rw [show k + n = n + k by omega] at ihk
            refine (dist_triangle _ (iteratedFDeriv ℝ j (U_n (n + k) p.1) p.2) _).trans ?_
            exact add_le_add ihk (hdist_le (n + k) p hp)
        have htail_sum : Summable (fun l : ℕ ↦ b (n + l)) := by
          simpa only [add_comm] using (summable_nat_add_iff n).mpr hb_sum
        exact hsum_k.trans (htail_sum.sum_le_tsum (Finset.range k) fun l _ ↦ hb_nn (n + l))
      have h_dist_lim : dist (iteratedFDeriv ℝ j (U_n n p.1) p.2) (Q_j p) ≤
          ∑' l : ℕ, b (n + l) := by
        have htend_dist : Tendsto
            (fun k ↦ dist (iteratedFDeriv ℝ j (U_n n p.1) p.2)
              (iteratedFDeriv ℝ j (U_n (k + n) p.1) p.2))
            atTop (𝓝 (dist (iteratedFDeriv ℝ j (U_n n p.1) p.2) (Q_j p))) :=
          tendsto_const_nhds.dist (h_lim.comp (tendsto_add_atTop_nat n))
        exact le_of_tendsto htend_dist (Eventually.of_forall h_bound_k)
      rw [dist_comm]
      exact h_dist_lim.trans_lt (hN n hn)
    choose Q_fn hQ_tend using fun j : Fin (m + 1) ↦ h_unif_conv j.1 (Nat.lt_succ_iff.mp j.2)
    let Q_series : ℝ → E → FormalMultilinearSeries ℝ E E := fun r z j ↦
      if hj : j ≤ m then Q_fn ⟨j, Nat.lt_succ_of_le hj⟩ (r, z) else 0
    have h_taylor : ∀ r ∈ Icc c d,
        HasFTaylorSeriesUpToOn (m : ℕ∞) (U r t) (Q_series r) (Metric.ball 0 R) := by
      intro r hr
      refine HasFTaylorSeriesUpToOn.of_tendstoLocallyUniformlyOn (l := atTop) Metric.isOpen_ball
        (fᵢ := fun n z ↦ U_n n r z)
        (qᵢ := fun n z ↦ ftaylorSeries ℝ (U_n n r) z) ?_ ?_ ?_
      · intro n
        exact ((anchoredParamPicard_flow_iter_rep hT hK ha hbound hm1 hg_meas hg_diff_m hMg hL_nn
          hg_bd0 hg_bd_m hcd ht n).1 r hr).contDiffOn.ftaylorSeriesWithin
          Metric.isOpen_ball.uniqueDiffOn |>.congr_series fun i _ z hz ↦
            iteratedFDerivWithin_of_isOpen i Metric.isOpen_ball hz
      · intro j hj
        have hjm : j ≤ m := by exact_mod_cast hj
        have hpre : Metric.ball (0 : E) R ⊆ (fun z ↦ (r, z)) ⁻¹' S_set :=
          fun z hz ↦ ⟨hr, Metric.ball_subset_closedBall hz⟩
        have htu : TendstoUniformlyOn (fun n z ↦ ftaylorSeries ℝ (U_n n r) z j)
            (fun z ↦ Q_series r z j) atTop (Metric.ball 0 R) := by
          have h1 := ((hQ_tend ⟨j, Nat.lt_succ_of_le hjm⟩).comp (fun z ↦ (r, z))).mono hpre
          refine h1.congr_right fun z _ ↦ ?_
          simp [Q_series, hjm]
        exact htu.tendstoLocallyUniformlyOn
      · intro z hz
        have hp : (r, z) ∈ S_set := ⟨hr, Metric.ball_subset_closedBall hz⟩
        have hp_dist : |r - t| ≤ d - c :=
          abs_sub_le_iff.mpr ⟨by linarith [hr.2, ht.1], by linarith [hr.1, ht.2]⟩
        set Λ : ℝ := K * Real.exp (a * (d - c)) * L
        have hΛ_nn : 0 ≤ Λ := by positivity
        have htend0 : Tendsto (fun n ↦ C₀ * (Λ * (d - c)) ^ n / (Nat.factorial n : ℝ))
            atTop (𝓝 0) := by
          have hsum_c : Summable (fun n : ℕ ↦ C₀ * (Λ * (d - c)) ^ n / (Nat.factorial n : ℝ)) := by
            simpa only [mul_div_assoc] using
              (Real.summable_pow_div_factorial (Λ * (d - c))).mul_left C₀
          exact hsum_c.tendsto_atTop_zero
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) htend0
        exact (hU0_bd n (r, z) hp).trans (by gcongr)
    have hU_contDiff : ∀ r ∈ Icc c d, ContDiffOn ℝ (m : ℕ∞) (U r t) (Metric.ball 0 R) :=
      fun r hr ↦ (h_taylor r hr).contDiffOn
    have hU_deriv_eq : ∀ (j : ℕ) (hj : j ≤ m), ∀ r ∈ Icc c d, ∀ z ∈ Metric.ball (0 : E) R,
        iteratedFDeriv ℝ j (U r t) z = Q_fn ⟨j, Nat.lt_succ_of_le hj⟩ (r, z) := by
      intro j hj r hr z hz
      have h_eq := (h_taylor r hr).eq_iteratedFDerivWithin_of_uniqueDiffOn (mod_cast hj)
        Metric.isOpen_ball.uniqueDiffOn hz
      rw [iteratedFDerivWithin_of_isOpen j Metric.isOpen_ball hz] at h_eq
      simpa [Q_series, hj] using h_eq.symm
    refine ⟨hU_contDiff, ?_, ?_⟩
    · intro j hj z hz
      have hpre : Icc c d ⊆ (fun r ↦ (r, z)) ⁻¹' S_set :=
        fun r hr ↦ ⟨hr, Metric.ball_subset_closedBall hz⟩
      have htu : TendstoUniformlyOn (fun n r ↦ iteratedFDeriv ℝ j (U_n n r) z)
          (fun r ↦ Q_fn ⟨j, Nat.lt_succ_of_le hj⟩ (r, z)) atTop (Icc c d) :=
        ((hQ_tend ⟨j, Nat.lt_succ_of_le hj⟩).comp (fun r ↦ (r, z))).mono hpre
      have hcont_Q : ContinuousOn (fun r ↦ Q_fn ⟨j, Nat.lt_succ_of_le hj⟩ (r, z)) (Icc c d) :=
        htu.continuousOn ((Eventually.of_forall fun n ↦
          (anchoredParamPicard_flow_iter_rep hT hK ha hbound hm1 hg_meas hg_diff_m hMg hL_nn
            hg_bd0 hg_bd_m hcd ht n).2.1 j hj z).frequently)
      exact hcont_Q.congr fun r hr ↦ hU_deriv_eq j hj r hr z hz
    · intro j hj1 hjm r hr z hz
      rw [hU_deriv_eq j hjm r hr z hz]
      have hp : (r, z) ∈ S_set := ⟨hr, Metric.ball_subset_closedBall hz⟩
      have h_lim := (hQ_tend ⟨j, Nat.lt_succ_of_le hjm⟩).tendsto_at hp
      have htend_norm : Tendsto (fun n ↦ ‖iteratedFDeriv ℝ j (U_n n r) z‖)
          atTop (𝓝 ‖Q_fn ⟨j, Nat.lt_succ_of_le hjm⟩ (r, z)‖) :=
        continuous_norm.continuousAt.tendsto.comp h_lim
      exact le_of_tendsto htend_norm
        (Eventually.of_forall fun n ↦ hC_bd hcd ht n r hr j hj1 hjm z)
  refine ⟨fun τ t ↦ ?_, fun j hj t z ↦ ?_, fun j hj1 hjm ↦ ⟨C_bd j, hC_bd_nn j, fun τ t z ↦ ?_⟩⟩
  · rw [contDiff_iff_contDiffAt]
    intro z₀
    set c := min t τ; set d := max t τ
    have hcd : c ≤ d := min_le_max
    have ht : t ∈ Icc c d := ⟨min_le_left _ _, le_max_left _ _⟩
    have hτ : τ ∈ Icc c d := ⟨min_le_right _ _, le_max_right _ _⟩
    have hR : 0 < ‖z₀‖ + 1 := by positivity
    exact ((hloc_conv c d t (‖z₀‖ + 1) hcd ht hR).1 τ hτ).contDiffAt
      (Metric.isOpen_ball.mem_nhds (by simp))
  · rw [continuous_iff_continuousAt]
    intro σ₀
    set c := min t σ₀ - 1; set d := max t σ₀ + 1
    have hcd : c ≤ d := by linarith [min_le_max (a := t) (b := σ₀)]
    have ht : t ∈ Icc c d := ⟨by linarith [min_le_left t σ₀], by linarith [le_max_left t σ₀]⟩
    have hσ₀ : σ₀ ∈ Ioo c d := ⟨by linarith [min_le_right t σ₀], by linarith [le_max_right t σ₀]⟩
    have hR : 0 < ‖z‖ + 1 := by positivity
    exact ((hloc_conv c d t (‖z‖ + 1) hcd ht hR).2.1 j hj z (by simp)).continuousAt
      (Icc_mem_nhds hσ₀.1 hσ₀.2)
  · set c := min t τ; set d := max t τ
    have hcd : c ≤ d := min_le_max
    have ht : t ∈ Icc c d := ⟨min_le_left _ _, le_max_left _ _⟩
    have hτ : τ ∈ Icc c d := ⟨min_le_right _ _, le_max_right _ _⟩
    exact (hloc_conv c d t (‖z‖ + 1) hcd ht (by positivity)).2.2 j hj1 hjm τ hτ z (by simp)

/-- Spatial $C^m$ regularity of the mild Carathéodory flow `U` of `(T, g)` and continuity of its
iterated spatial derivatives in time, when `g` is $C^{m+1}$-Carathéodory with uniform derivative
bounds up to order $m + 1$ and global Lipschitz constant $L \le 1$. -/
theorem flatConjMildFlow_contDiff {T : ℝ → ℝ → E →L[ℝ] E} (hT : IsInvertibleWholeLineEvol T)
    {K a : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hbound : ∀ t s : ℝ, ‖T t s‖ ≤ K * Real.exp (a * |t - s|))
    (m : ℕ) {g : ℝ → E → E}
    (hg_meas : ∀ y : E, AEStronglyMeasurable (fun r ↦ g r y) volume)
    (hg_diff : ∀ᵐ r ∂volume, ContDiff ℝ ((m + 1 : ℕ) : ℕ∞) (g r))
    {M₀ M_g L : ℝ} (hMg : 0 ≤ M_g) (hL_nn : 0 ≤ L) (hL_le : L ≤ 1)
    (hg_bd0 : ∀ᵐ r ∂volume, ∀ y : E, ‖g r y‖ ≤ M₀ + L * ‖y‖)
    (hg_lip : ∀ᵐ r ∂volume, ∀ x y : E, ‖g r x - g r y‖ ≤ L * ‖x - y‖)
    (hg_bd : ∀ᵐ r ∂volume, ∀ j, 1 ≤ j → j ≤ m + 1 → ∀ y : E,
      ‖iteratedFDeriv ℝ j (g r) y‖ ≤ M_g)
    {U : ℝ → ℝ → E → E} (hU : IsMildCaratheodoryFlow T g U) :
    (∀ τ t : ℝ, ContDiff ℝ (m : ℕ∞) (U τ t)) ∧
    (∀ j ≤ m, ∀ t : ℝ, ∀ z : E, Continuous (fun σ ↦ iteratedFDeriv ℝ j (U σ t) z)) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · refine ⟨fun τ t ↦ ?_, fun j hj t z ↦ ?_⟩
    · rw [show (((0 : ℕ) : ℕ∞) : ℕ∞ω) = 0 from rfl, contDiff_zero]
      exact (flatConjMildFlow_continuous_uncurry_snd hK hbound hL_nn hg_lip hU τ).comp
        (continuous_const.prodMk continuous_id)
    · obtain rfl : j = 0 := Nat.le_zero.mp hj
      have hcont0 : Continuous (fun σ ↦ U σ t z) := hU.isNonlinearWholeLineEvol.continuous t z
      have heq : (fun σ ↦ iteratedFDeriv ℝ 0 (U σ t) z) =
          fun σ ↦ (continuousMultilinearCurryFin0 ℝ E E).symm (U σ t z) := by
        ext σ v; simp [iteratedFDeriv_zero_eq_comp]
      rw [heq]
      exact (continuousMultilinearCurryFin0 ℝ E E).symm.continuous.comp hcont0
  · obtain ⟨h1, h2, -⟩ := anchoredParamPicard_flow_smooth_and_bound_pos hT hK ha hbound
      (Nat.pos_of_ne_zero hm0) hg_meas hg_diff hMg hL_nn hL_le hg_bd0 hg_lip hg_bd hU
    exact ⟨h1, h2⟩

/-- Sharp exponential derivative growth bounds for the mild Carathéodory flow `U` of `(T, g)`:
for every `1 ≤ j ≤ m`, `‖D_z^j U(τ, t) z‖ ≤ C_j exp (j * (a + K + 1) * |τ - t|)`, where the
growth rate `a + K + 1` depends only on `a` and `K`. -/
theorem flatConjMildFlow_iteratedFDeriv_bound {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) {K a : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hbound : ∀ t s : ℝ, ‖T t s‖ ≤ K * Real.exp (a * |t - s|))
    (m : ℕ) {g : ℝ → E → E}
    (hg_meas : ∀ y : E, AEStronglyMeasurable (fun r ↦ g r y) volume)
    (hg_diff : ∀ᵐ r ∂volume, ContDiff ℝ ((m + 1 : ℕ) : ℕ∞) (g r))
    {M₀ M_g L : ℝ} (hMg : 0 ≤ M_g) (hL_nn : 0 ≤ L) (hL_le : L ≤ 1)
    (hg_bd0 : ∀ᵐ r ∂volume, ∀ y : E, ‖g r y‖ ≤ M₀ + L * ‖y‖)
    (hg_lip : ∀ᵐ r ∂volume, ∀ x y : E, ‖g r x - g r y‖ ≤ L * ‖x - y‖)
    (hg_bd : ∀ᵐ r ∂volume, ∀ j, 1 ≤ j → j ≤ m + 1 → ∀ y : E,
      ‖iteratedFDeriv ℝ j (g r) y‖ ≤ M_g)
    {U : ℝ → ℝ → E → E} (hU : IsMildCaratheodoryFlow T g U) :
    ∀ j, 1 ≤ j → j ≤ m → ∃ C_j : ℝ, 0 ≤ C_j ∧
      ∀ τ t : ℝ, ∀ z : E, ‖iteratedFDeriv ℝ j (U τ t) z‖ ≤
        C_j * Real.exp (j * (a + K + 1) * |τ - t|) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · intro j hj1 hj0; omega
  · exact (anchoredParamPicard_flow_smooth_and_bound_pos hT hK ha hbound
      (Nat.pos_of_ne_zero hm0) hg_meas hg_diff hMg hL_nn hL_le hg_bd0 hg_lip hg_bd hU).2.2

end FlowSmooth

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Positive `[Nontrivial]` witness: for `expContractionEvol` with `g = 0`, the flow
`fun t s x ↦ expContractionEvol t s x` is `C^m` in space and satisfies time continuity of all
spatial derivatives. -/
theorem flatConjMildFlow_contDiff_expContractionEvol (m : ℕ) :
    (∀ τ t : ℝ, ContDiff ℝ (m : ℕ∞) (fun x : E ↦ expContractionEvol τ t x)) ∧
    (∀ j ≤ m, ∀ t : ℝ, ∀ z : E,
      Continuous (fun σ ↦ iteratedFDeriv ℝ j (fun x : E ↦ expContractionEvol σ t x) z)) :=
  flatConjMildFlow_contDiff isInvertibleWholeLineEvol_expContractionEvol zero_le_one zero_le_one
    (fun t s ↦ by
      rw [expContractionEvol_def, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
        one_mul, one_mul]
      exact (mul_le_of_le_one_right (Real.exp_pos _).le ContinuousLinearMap.norm_id_le).trans
        (Real.exp_le_exp.mpr (neg_le_abs (t - s))))
    m (fun _ ↦ aestronglyMeasurable_const) (Eventually.of_forall fun _ ↦ contDiff_const)
    (M₀ := 0) (M_g := 0) (L := 0) le_rfl le_rfl zero_le_one
    (Eventually.of_forall fun _ _ ↦ by simp)
    (Eventually.of_forall fun _ _ _ ↦ by simp)
    (Eventually.of_forall fun _ _ _ _ _ ↦ by simp)
    isMildCaratheodoryFlow_expContractionEvol

omit [FiniteDimensional ℝ E] in
/-- Negative `[Nontrivial]` witness: on nontrivial `E`, if `m = 1` and `g t x = ‖x‖ • v₀`
with `v₀ ≠ 0`, then `g` fails the `C^2`-Carathéodory hypothesis `∀ᵐ r, ContDiff ℝ 2 (g r)`. -/
theorem not_ae_contDiff_two_norm_smul {v₀ : E} (hv₀ : v₀ ≠ 0) :
    ¬ (∀ᵐ (_r : ℝ) ∂volume, ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) (fun x : E ↦ ‖x‖ • v₀)) := by
  intro h
  obtain ⟨_, ht⟩ := h.exists
  have hdiff : DifferentiableAt ℝ (fun x : E ↦ ‖x‖ • v₀) 0 := (ht.differentiable (by norm_num)) 0
  set u : E := ‖v₀‖⁻¹ • v₀
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
  have hcomp : DifferentiableAt ℝ (fun s : ℝ ↦ |s| • v₀) 0 :=
    ((hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id (0 : ℝ)).smul_const u)
      (zero_smul ℝ u).symm).differentiableAt).congr_of_eventuallyEq (Eventually.of_forall fun s ↦
        by change |s| • v₀ = ‖s • u‖ • v₀; rw [norm_smul, Real.norm_eq_abs, hu_norm, mul_one])
  set d := deriv (fun s : ℝ ↦ |s| • v₀) 0
  have hpos : d = v₀ := by
    refine tendsto_nhds_unique (by simpa only [slope_def_module, zero_add] using
      hcomp.hasDerivAt.tendsto_slope_zero_right) (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp [abs_of_pos ht, smul_smul, inv_mul_cancel₀ ht.ne']
  have hneg : d = -v₀ := by
    refine tendsto_nhds_unique (by simpa only [slope_def_module, zero_add] using
      hcomp.hasDerivAt.tendsto_slope_zero_left) (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    simp [abs_of_neg ht, smul_smul, inv_mul_cancel₀ ht.ne]
  have hv2 : (2 : ℝ) • v₀ = 0 := by rw [two_smul]; nth_rw 1 [← hpos]; rw [hneg, neg_add_cancel]
  exact hv₀ ((smul_eq_zero.mp hv2).resolve_left (by norm_num))

end Witnesses

end Dynamics
