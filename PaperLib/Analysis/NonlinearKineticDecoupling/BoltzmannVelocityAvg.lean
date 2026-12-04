module

public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannResolvent
public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannWeakTools
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

import TauCeti.MeasureTheory.Function.Lp.FrechetKolmogorov

/-!
# Velocity Averaging Compactness for the Boltzmann Transport Equation

Golse–Lions–Perthame–Sentis $L^1$ velocity averaging compactness for the DiPerna–Lions
renormalized Boltzmann proof, combining the physical-space resolvent splitting and Plancherel
multiplier decay from `BoltzmannResolvent` with Fréchet–Kolmogorov compactness.

## Main declarations

- `MeasureTheory.exists_subseq_tendsto_L1_velocityAvg`: strong $L^1$ relative compactness of
  velocity averages $\int \psi(v) g_n(t, x, v)\,dv$ for uniformly bounded, compactly supported
  characteristic solutions of $(\partial_t + v \cdot \nabla_x) g_n = h_n$ with uniformly
  $L^1$-bounded sources.
- `MeasureTheory.tendsto_L1_velocityAvg_of_tendstoWeakL1`: full-sequence strong $L^1$ convergence
  of velocity averages when $g_n \rightharpoonup g_{\mathrm{lim}}$ weakly in $L^1$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

section VelocityAveragingCompactness

private lemma totallyBounded_of_approx {X : Type*} [PseudoMetricSpace X] {s : Set X}
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ t : Set X, TotallyBounded t ∧
      ∀ x ∈ s, ∃ y ∈ t, dist x y ≤ ε) :
    TotallyBounded s := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨t, ht, hst⟩ := happrox (ε / 4) (by linarith)
  obtain ⟨F, hF_fin, hF_cov⟩ := Metric.totallyBounded_iff.mp ht (ε / 4) (by linarith)
  refine ⟨F, hF_fin, fun x hx ↦ ?_⟩
  obtain ⟨y, hyT, hxy⟩ := hst x hx
  have hyF := hF_cov hyT
  rw [mem_iUnion₂] at hyF ⊢
  obtain ⟨z, hzF, hyz⟩ := hyF
  refine ⟨z, hzF, ?_⟩
  rw [Metric.mem_ball] at hyz ⊢
  exact (dist_triangle x y z).trans_lt (by linarith)

private lemma totallyBounded_cutoff_resolventAvg {d : ℕ}
    {R0 C_W1 C_Winf : ℝ} (hC_W1 : 0 ≤ C_W1) (hC_Winf : 0 ≤ C_Winf)
    {η : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {ρW : ℕ → EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hη_cont : Continuous η)
    (hη_bdd : ∀ y, 0 ≤ η y ∧ η y ≤ 1)
    (hη_supp : ∀ y, y ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) (R0 + 1) → η y = 0)
    (hρW_int : ∀ n, Integrable (ρW n) volume)
    (hρW_L1 : ∀ n, ∫ y, |ρW n y| ≤ C_W1)
    (hρW_sq_int : ∀ n, Integrable (fun y ↦ (ρW n y) ^ 2) volume ∧
      ∫ y, (ρW n y) ^ 2 ≤ C_Winf * C_W1)
    (hρW_trans_L2 : ∀ ε₂ : ℝ, 0 < ε₂ → ∃ δ₂ : ℝ, 0 < δ₂ ∧
      ∀ n (a : EuclideanSpace ℝ (Fin (d + 1))), ‖a‖ < δ₂ →
        ∫ y, (ρW n (y + a) - ρW n y) ^ 2 ≤ ε₂)
    (hηρW_int : ∀ n, Integrable (fun y ↦ η y * ρW n y) volume) :
    TotallyBounded (Set.range fun n ↦ (hηρW_int n).toL1 (fun y ↦ η y * ρW n y)) := by
  let S := EuclideanSpace ℝ (Fin (d + 1))
  let ηρW : ℕ → S → ℝ := fun n y ↦ η y * ρW n y
  refine TauCeti.totallyBounded_of_comp_add_sub_of_isBounded_of_ae_eq_zero_compl
    (p := 1) ENNReal.one_ne_top
    (s := Metric.closedBall (0 : S) (R0 + 1)) Metric.isBounded_closedBall
    (fun f hf ↦ ?_) (M := ENNReal.ofReal C_W1) ENNReal.ofReal_ne_top
    (fun f hf ↦ ?_) (fun ε₁ hε₁ ↦ ?_)
  · rcases hf with ⟨n, rfl⟩
    filter_upwards [(hηρW_int n).coeFn_toL1] with y hy hy_out
    rw [hy, hη_supp y hy_out, zero_mul]
  · rcases hf with ⟨n, rfl⟩
    rw [eLpNorm_congr_ae (hηρW_int n).coeFn_toL1,
      eLpNorm_one_eq_lintegral_eNorm (hηρW_int n).aestronglyMeasurable]
    simp_rw [← ofReal_norm, Real.norm_eq_abs]
    rw [← ofReal_integral_eq_lintegral_ofReal (hηρW_int n).abs
      (Eventually.of_forall fun _ ↦ abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ((integral_mono (hηρW_int n).abs (hρW_int n).abs fun y ↦ by
      rw [abs_mul, abs_of_nonneg (hη_bdd y).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hη_bdd y).2).trans (hρW_L1 n))
  · let r : ℝ := if ε₁ = ⊤ then 1 else ε₁.toReal / 2
    have hr_pos : 0 < r := by
      dsimp only [r]; split_ifs with htop
      · exact zero_lt_one
      · exact div_pos (ENNReal.toReal_pos hε₁.ne' htop) two_pos
    have hr_le : ENNReal.ofReal r ≤ ε₁ := by
      dsimp only [r]; split_ifs with htop
      · subst htop; exact le_top
      · refine (ENNReal.ofReal_le_ofReal (by
          have hnn : 0 ≤ ε₁.toReal := ENNReal.toReal_nonneg; linarith)).trans_eq
          (ENNReal.ofReal_toReal htop)
    let K2 : Set S := Metric.closedBall (0 : S) (R0 + 2)
    have hK2_vol : 0 ≤ volume.real K2 := ENNReal.toReal_nonneg
    let ε₂ : ℝ := r ^ 2 / (4 * (volume.real K2 + 1))
    have hε₂_pos : 0 < ε₂ := by positivity
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hρW_trans_L2 ε₂ hε₂_pos
    have hη_uc : UniformContinuous η :=
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R0 + 1))
        fun y hy ↦ by by_contra h; exact hy (hη_supp y h)).uniformContinuous_of_continuous hη_cont
    let δ_η : ℝ := Real.sqrt (ε₂ / (C_Winf * C_W1 + 1))
    have hδη_pos : 0 < δ_η := Real.sqrt_pos.mpr (by positivity)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuous_iff.mp hη_uc δ_η hδη_pos
    refine ⟨min 1 (min δ₁ δ₂), lt_min zero_lt_one (lt_min hδ₁_pos hδ₂_pos), fun f hf a ha ↦ ?_⟩
    rcases hf with ⟨n, rfl⟩
    have ha1 : ‖a‖ < 1 := lt_of_lt_of_le ha (min_le_left _ _)
    have ha_δ1 : ‖a‖ < δ₁ := lt_of_lt_of_le ha ((min_le_right _ _).trans (min_le_left _ _))
    have ha_δ2 : ‖a‖ < δ₂ := lt_of_lt_of_le ha ((min_le_right _ _).trans (min_le_right _ _))
    have hη_diff : ∀ y : S, |η (y + a) - η y| ≤ δ_η := fun y ↦
      (hδ₁ (by simpa [dist_eq_norm] using ha_δ1 : dist (y + a) y < δ₁)).le
    have htrans_ae : (fun y : S ↦ ((hηρW_int n).toL1 (ηρW n)) (y + a) -
        ((hηρW_int n).toL1 (ηρW n)) y) =ᵐ[volume] fun y ↦ ηρW n (y + a) - ηρW n y := by
      have h1 := (measurePreserving_add_right volume a).quasiMeasurePreserving.ae_eq_comp
        (hηρW_int n).coeFn_toL1
      filter_upwards [h1, (hηρW_int n).coeFn_toL1] with y hy1 hy2
      dsimp only [Function.comp_apply] at hy1; rw [hy1, hy2]
    have hdiff_int : Integrable (fun y : S ↦ ηρW n (y + a) - ηρW n y) volume :=
      ((hηρW_int n).comp_add_right a).sub (hηρW_int n)
    rw [eLpNorm_congr_ae htrans_ae,
      eLpNorm_one_eq_lintegral_eNorm hdiff_int.aestronglyMeasurable]
    simp_rw [← ofReal_norm, Real.norm_eq_abs]
    rw [← ofReal_integral_eq_lintegral_ofReal hdiff_int.abs
      (Eventually.of_forall fun _ ↦ abs_nonneg _)]
    refine (ENNReal.ofReal_le_ofReal ?_).trans hr_le
    have hsupp_K2 : ∀ y : S, y ∉ K2 → ηρW n (y + a) - ηρW n y = 0 := fun y hy ↦ by
      have hy_gt : R0 + 2 < ‖y‖ := by
        simpa [K2, Metric.mem_closedBall, dist_zero_right] using hy
      have h1 : y ∉ Metric.closedBall (0 : S) (R0 + 1) := by
        simp only [Metric.mem_closedBall, dist_zero_right, not_le]; linarith
      have h2 : y + a ∉ Metric.closedBall (0 : S) (R0 + 1) := by
        simp only [Metric.mem_closedBall, dist_zero_right, not_le]
        have htri := norm_add_le (y + a) (-a)
        rw [add_neg_cancel_right, norm_neg] at htri; linarith
      dsimp only [ηρW]; rw [hη_supp (y + a) h2, hη_supp y h1]; ring
    have hsq_pt : ∀ y : S, (ηρW n (y + a) - ηρW n y) ^ 2 ≤
        2 * ((η (y + a) - η y) ^ 2 * (ρW n (y + a)) ^ 2) +
        2 * (ρW n (y + a) - ρW n y) ^ 2 := fun y ↦ by
      dsimp only [ηρW]
      have hsp : η (y + a) * ρW n (y + a) - η y * ρW n y =
          (η (y + a) - η y) * ρW n (y + a) + η y * (ρW n (y + a) - ρW n y) := by ring
      rw [hsp]
      have hη2 : (η y) ^ 2 ≤ 1 := by nlinarith [(hη_bdd y).1, (hη_bdd y).2]
      nlinarith [sq_nonneg ((η (y + a) - η y) * ρW n (y + a) -
        η y * (ρW n (y + a) - ρW n y)), sq_nonneg (ρW n (y + a) - ρW n y)]
    have hsq1_int : Integrable (fun y : S ↦ (η (y + a) - η y) ^ 2 * (ρW n (y + a)) ^ 2) volume :=
      (((hρW_sq_int n).1.comp_add_right a).const_mul (δ_η ^ 2)).mono'
        ((((hη_cont.comp (continuous_add_const a)).sub hη_cont).aestronglyMeasurable.pow
          2).mul (((hρW_int n).comp_add_right a).aestronglyMeasurable.pow 2))
        (Eventually.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), ← sq_abs (η _ - _)]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (abs_nonneg _) (hη_diff y) 2) (sq_nonneg _))
    have hsq2_int : Integrable (fun y : S ↦ (ρW n (y + a) - ρW n y) ^ 2) volume :=
      ((((hρW_sq_int n).1.comp_add_right a).add (hρW_sq_int n).1).const_mul 2).mono'
        ((((hρW_int n).comp_add_right a).sub (hρW_int n)).aestronglyMeasurable.pow 2)
        (Eventually.of_forall fun y ↦ by
          dsimp only [Pi.add_apply]
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          nlinarith [sq_nonneg (ρW n (y + a) + ρW n y)])
    have hη_sq_int : Integrable (fun y : S ↦ (ηρW n (y + a) - ηρW n y) ^ 2) volume :=
      ((hsq1_int.const_mul 2).add (hsq2_int.const_mul 2)).mono'
        ((((hηρW_int n).comp_add_right a).sub (hηρW_int n)).aestronglyMeasurable.pow 2)
        (Eventually.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq_pt y)
    have hL2_est : ∫ y : S, (ηρW n (y + a) - ηρW n y) ^ 2 ≤ 4 * ε₂ := by
      have h1 : ∫ y : S, (ηρW n (y + a) - ηρW n y) ^ 2 ≤
          (2 * ∫ y : S, (η (y + a) - η y) ^ 2 * (ρW n (y + a)) ^ 2) +
          (2 * ∫ y : S, (ρW n (y + a) - ρW n y) ^ 2) := by
        calc (∫ y : S, (ηρW n (y + a) - ηρW n y) ^ 2)
            ≤ ∫ y : S, (2 * ((η (y + a) - η y) ^ 2 * (ρW n (y + a)) ^ 2) +
                2 * (ρW n (y + a) - ρW n y) ^ 2) :=
              integral_mono hη_sq_int ((hsq1_int.const_mul 2).add (hsq2_int.const_mul 2)) hsq_pt
          _ = (∫ y : S, 2 * ((η (y + a) - η y) ^ 2 * (ρW n (y + a)) ^ 2)) +
              (∫ y : S, 2 * (ρW n (y + a) - ρW n y) ^ 2) :=
              integral_add (hsq1_int.const_mul 2) (hsq2_int.const_mul 2)
          _ = (2 * ∫ y : S, (η (y + a) - η y) ^ 2 * (ρW n (y + a)) ^ 2) +
              (2 * ∫ y : S, (ρW n (y + a) - ρW n y) ^ 2) := by
              rw [integral_const_mul, integral_const_mul]
      have h2 : ∫ y : S, (η (y + a) - η y) ^ 2 * (ρW n (y + a)) ^ 2 ≤ ε₂ := by
        calc (∫ y : S, (η (y + a) - η y) ^ 2 * (ρW n (y + a)) ^ 2)
            ≤ ∫ y : S, δ_η ^ 2 * (ρW n (y + a)) ^ 2 :=
              integral_mono hsq1_int (((hρW_sq_int n).1.comp_add_right a).const_mul (δ_η ^ 2))
                fun y ↦ by
                  rw [← sq_abs (η (y + a) - η y)]
                  exact mul_le_mul_of_nonneg_right
                    (pow_le_pow_left₀ (abs_nonneg _) (hη_diff y) 2) (sq_nonneg _)
          _ = δ_η ^ 2 * ∫ y : S, (ρW n y) ^ 2 := by
              rw [integral_const_mul, integral_add_right_eq_self (fun y ↦ (ρW n y) ^ 2) a]
          _ ≤ δ_η ^ 2 * (C_Winf * C_W1) :=
              mul_le_mul_of_nonneg_left (hρW_sq_int n).2 (sq_nonneg _)
          _ ≤ ε₂ := by
              rw [Real.sq_sqrt (by positivity), div_mul_eq_mul_div,
                div_le_iff₀ (by positivity)]
              nlinarith [hε₂_pos, mul_nonneg hC_Winf hC_W1]
      have h3 : ∫ y : S, (ρW n (y + a) - ρW n y) ^ 2 ≤ ε₂ := hδ₂ n a ha_δ2
      calc (∫ y : S, (ηρW n (y + a) - ηρW n y) ^ 2)
          ≤ (2 * ∫ y : S, (η (y + a) - η y) ^ 2 * (ρW n (y + a)) ^ 2) +
              (2 * ∫ y : S, (ρW n (y + a) - ρW n y) ^ 2) := h1
        _ ≤ 2 * ε₂ + 2 * ε₂ :=
              add_le_add (mul_le_mul_of_nonneg_left h2 two_pos.le)
                (mul_le_mul_of_nonneg_left h3 two_pos.le)
        _ = 4 * ε₂ := by ring
    have hK2_eq : ∫ y : S, |ηρW n (y + a) - ηρW n y| =
        ∫ y in K2, (1 : ℝ) * |ηρW n (y + a) - ηρW n y| := by
      rw [← integral_indicator measurableSet_closedBall]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by
        by_cases hy : y ∈ K2
        · rw [indicator_of_mem hy, one_mul]
        · rw [indicator_of_notMem hy]; dsimp only; rw [hsupp_K2 y hy, abs_zero])
    have hCS_K2 := sq_integral_mul_le (μ := volume.restrict K2)
      (a := fun _ : S ↦ (1 : ℝ)) (b := fun y : S ↦ |ηρW n (y + a) - ηρW n y|)
      (integrableOn_const (C := (1 : ℝ) ^ 2) (s := K2) (hs := measure_closedBall_lt_top.ne))
      (by simpa [IntegrableOn, sq_abs] using hη_sq_int.integrableOn (s := K2))
      (by simpa [IntegrableOn, one_mul] using hdiff_int.abs.integrableOn (s := K2))
    rw [← hK2_eq] at hCS_K2
    have hsq_le : (∫ y : S, |ηρW n (y + a) - ηρW n y|) ^ 2 ≤ r ^ 2 := by
      calc (∫ y : S, |ηρW n (y + a) - ηρW n y|) ^ 2
          ≤ (∫ _ in K2, (1 : ℝ) ^ 2) * ∫ y in K2, |ηρW n (y + a) - ηρW n y| ^ 2 := hCS_K2
        _ ≤ volume.real K2 * ∫ y : S, (ηρW n (y + a) - ηρW n y) ^ 2 := by
            simp only [one_pow, integral_const, smul_eq_mul, mul_one, sq_abs,
              Measure.real, Measure.restrict_apply_univ]
            exact mul_le_mul_of_nonneg_left
              (setIntegral_le_integral hη_sq_int (Eventually.of_forall fun _ ↦ sq_nonneg _))
              hK2_vol
        _ ≤ volume.real K2 * (4 * ε₂) := mul_le_mul_of_nonneg_left hL2_est hK2_vol
        _ ≤ r ^ 2 := by
            dsimp only [ε₂]
            rw [← mul_assoc, mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith [sq_nonneg r]
    nlinarith [integral_nonneg (μ := volume) (fun y : S ↦ abs_nonneg (ηρW n (y + a) - ηρW n y)),
      hr_pos]

/-- **Golse–Lions–Perthame–Sentis $L^1$ Velocity Averaging Compactness Theorem**:
if a sequence $g_n$ of uniformly bounded, uniformly compactly supported phase-space functions
satisfies the characteristic transport equation $(\partial_t + v \cdot \nabla_x) g_n = h_n$ with
$h_n$ uniformly bounded in $L^1(\mathbb{R} \times \mathbb{R}^d \times \mathbb{R}^d)$, then for
every bounded measurable velocity weight $\psi$, the velocity averages
$\rho_n(t, x) = \int \psi(v) g_n(t, x, v) \, dv$ admit a strongly $L^1(\mathbb{R} \times
\mathbb{R}^d)$-convergent subsequence. -/
theorem exists_subseq_tendsto_L1_velocityAvg {d : ℕ} (hd : 1 ≤ d)
    {T Rx Rv Mg Mh Mψ : ℝ} (hT : 0 < T) (hRx : 0 < Rx) (hRv : 0 < Rv)
    (hMg : 0 ≤ Mg) (hMh : 0 ≤ Mh) (hMψ : 0 ≤ Mψ)
    {g h : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : ∀ n, Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)) ↦ g n q.1 q.2.1 q.2.2))
    (hh_meas : ∀ n, Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)) ↦ h n q.1 q.2.1 q.2.2))
    (hψ_meas : Measurable ψ) (hψ_bdd : ∀ v, |ψ v| ≤ Mψ)
    (hg_bdd : ∀ n t x v, |g n t x v| ≤ Mg)
    (hg_supp : ∀ n t x v, (t ∉ Set.Ioo 0 T ∨ Rx < ‖x‖ ∨ Rv < ‖v‖) → g n t x v = 0)
    (hh_int : ∀ n, Integrable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)) ↦ h n q.1 q.2.1 q.2.2) volume)
    (hh_L1 : ∀ n, ∫ q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
        |h n q.1 q.2.1 q.2.2| ≤ Mh)
    (hchar : ∀ n, ∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ∂volume,
        ∀ t₁ t₂ : ℝ, g n t₂ (p.1 + t₂ • p.2) p.2 - g n t₁ (p.1 + t₁ • p.2) p.2 =
          ∫ s in t₁..t₂, h n s (p.1 + s • p.2) p.2) :
    ∃ (φ : ℕ → ℕ) (ρLim : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
      StrictMono φ ∧ Measurable ρLim ∧ Integrable ρLim volume ∧
      Tendsto (fun k ↦ ∫ p : ℝ × EuclideanSpace ℝ (Fin d),
          |(∫ v, ψ v * g (φ k) p.1 p.2 v) - ρLim p|) atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin d)
  let S := EuclideanSpace ℝ (Fin (d + 1))
  let e : (ℝ × E) ≃ᵐ S := spacetimeEquiv d
  have he_mp : MeasurePreserving e volume volume := measurePreserving_spacetimeEquiv d
  have he_symm_mp : MeasurePreserving e.symm volume volume :=
    measurePreserving_spacetimeEquiv_symm d
  let G : ℕ → S → E → ℝ := fun n y v ↦ g n (e.symm y).1 (e.symm y).2 v
  let H : ℕ → S → E → ℝ := fun n y v ↦ h n (e.symm y).1 (e.symm y).2 v
  have hG_meas : ∀ n, Measurable (Function.uncurry (G n)) := fun n ↦
    (hg_meas n).comp ((e.symm.measurable.comp measurable_fst).fst.prodMk
      ((e.symm.measurable.comp measurable_fst).snd.prodMk measurable_snd))
  have hH_meas : ∀ n, Measurable (Function.uncurry (H n)) := fun n ↦
    (hh_meas n).comp ((e.symm.measurable.comp measurable_fst).fst.prodMk
      ((e.symm.measurable.comp measurable_fst).snd.prodMk measurable_snd))
  let R0 : ℝ := T + Rx + 1
  have hR0 : 0 < R0 := by positivity
  let K_S : Set S := Metric.closedBall (0 : S) R0
  let B_v : Set E := Metric.closedBall (0 : E) Rv
  have hG_supp : ∀ n y v, (y ∉ K_S ∨ v ∉ B_v) → G n y v = 0 := fun n y v hy ↦ by
    refine hg_supp n (e.symm y).1 (e.symm y).2 v ?_
    rcases hy with hyS | hvB
    · by_contra hnot; push Not at hnot; apply hyS
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖y‖ ^ 2 = (e.symm y).1 ^ 2 + ‖(e.symm y).2‖ ^ 2 := by
        simpa [e] using norm_sq_spacetimeEquiv d (e.symm y)
      have hsq_le : ‖y‖ ^ 2 ≤ R0 ^ 2 := by
        rw [hsq]
        have ht2 : (e.symm y).1 ^ 2 ≤ T ^ 2 := by nlinarith [hnot.1.1, hnot.1.2]
        have hx2 : ‖(e.symm y).2‖ ^ 2 ≤ Rx ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnot.2.1 2
        dsimp only [R0]; nlinarith
      nlinarith [norm_nonneg y]
    · right; right; simpa [B_v, Metric.mem_closedBall, dist_zero_right] using hvB
  have hfin_KB : (volume.prod volume : Measure (S × E)) (K_S ×ˢ B_v) < ∞ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_closedBall_lt_top measure_closedBall_lt_top
  have hG_int : ∀ n, Integrable (Function.uncurry (G n)) (volume.prod volume) := fun n ↦
    ((integrableOn_const (C := Mg) (hs := hfin_KB.ne)).integrable_indicator
      (measurableSet_closedBall.prod measurableSet_closedBall)).mono'
      (hG_meas n).aestronglyMeasurable (Eventually.of_forall fun p ↦ by
        by_cases hp : p ∈ K_S ×ˢ B_v
        · rw [indicator_of_mem hp, Real.norm_eq_abs]; exact hg_bdd n _ _ _
        · rw [indicator_of_notMem hp, Real.norm_eq_abs]
          dsimp only [Function.uncurry]; rw [hG_supp n p.1 p.2 (not_and_or.mp hp), abs_zero])
  have hG_L1 : ∀ n, ∫ p : S × E, |G n p.1 p.2| ≤
      Mg * volume.real K_S * volume.real B_v := fun n ↦ by
    have hle := integral_mono (hG_int n).abs
      ((integrableOn_const (C := Mg) (hs := hfin_KB.ne)).integrable_indicator
        (measurableSet_closedBall.prod measurableSet_closedBall)) fun p ↦ by
      dsimp only [Function.uncurry]
      by_cases hp : p ∈ K_S ×ˢ B_v
      · rw [indicator_of_mem hp]; exact hg_bdd n _ _ _
      · rw [indicator_of_notMem hp, hG_supp n p.1 p.2 (not_and_or.mp hp), abs_zero]
    rw [integral_indicator (measurableSet_closedBall.prod measurableSet_closedBall),
      integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ, Measure.prod_prod,
      ENNReal.toReal_mul] at hle
    rw [Measure.volume_eq_prod]
    simpa [Function.uncurry, K_S, B_v, Measure.real, mul_assoc, mul_comm, mul_left_comm] using hle
  let eSE : (S × E) ≃ᵐ (ℝ × (E × E)) :=
    (e.symm.prodCongr (MeasurableEquiv.refl E)).trans MeasurableEquiv.prodAssoc
  have heSE_mp : MeasurePreserving eSE (volume.prod volume) volume := by
    have h1 : MeasurePreserving (Prod.map e.symm (id : E → E))
        (volume.prod volume) ((volume.prod volume).prod volume) := by
      have h0 := he_symm_mp.prod (MeasurePreserving.id (volume : Measure E))
      rwa [Measure.volume_eq_prod (α := ℝ) (β := E)] at h0
    have h2 : MeasurePreserving (MeasurableEquiv.prodAssoc : ((ℝ × E) × E) ≃ᵐ (ℝ × (E × E)))
        ((volume.prod volume).prod volume) (volume.prod (volume.prod volume)) :=
      measurePreserving_prodAssoc volume volume volume
    have hfun : (⇑eSE : S × E → ℝ × (E × E)) = ⇑MeasurableEquiv.prodAssoc ∘ Prod.map e.symm id :=
      funext fun ⟨_, _⟩ ↦ rfl
    rw [hfun, Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact h2.comp h1
  have hH_int : ∀ n, Integrable (Function.uncurry (H n)) (volume.prod volume) := fun n ↦
    (heSE_mp.integrable_comp_emb eSE.measurableEmbedding).mpr (hh_int n)
  have hH_L1 : ∀ n, ∫ p : S × E, |H n p.1 p.2| ≤ Mh := fun n ↦ by
    have h1 := heSE_mp.integral_comp eSE.measurableEmbedding
      (fun q : ℝ × (E × E) ↦ |h n q.1 q.2.1 q.2.2|)
    change (∫ p : S × E, |H n p.1 p.2| ∂volume.prod volume) =
      ∫ q : ℝ × (E × E), |h n q.1 q.2.1 q.2.2| at h1
    exact h1.le.trans (hh_L1 n)
  let ρS : ℕ → S → ℝ := fun n y ↦ ∫ v, ψ v * G n y v
  have hρS_supp : ∀ n y, y ∉ K_S → ρS n y = 0 := fun n y hy ↦ by
    dsimp only [ρS]
    have h0 : (fun v ↦ ψ v * G n y v) = fun _ ↦ 0 := funext fun v ↦ by
      rw [hG_supp n y v (Or.inl hy), mul_zero]
    rw [h0, integral_zero]
  have hρS_int : ∀ n, Integrable (ρS n) volume := fun n ↦
    (((hG_int n).norm.const_mul Mψ).mono'
      ((hψ_meas.comp measurable_snd).mul (hG_meas n)).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by
        dsimp only [Pi.mul_apply, Function.comp_apply, Function.uncurry]
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hψ_bdd p.2) (abs_nonneg _))).integral_prod_left
  let ηb : ContDiffBump (0 : S) := ⟨R0, R0 + 1, hR0, by linarith⟩
  let η : S → ℝ := ηb
  have hη_cont : Continuous η := ηb.continuous
  have hη_bdd : ∀ y : S, 0 ≤ η y ∧ η y ≤ 1 := fun y ↦ ⟨ηb.nonneg, ηb.le_one⟩
  have hη_one : ∀ y ∈ K_S, η y = 1 := fun y hy ↦ ηb.one_of_mem_closedBall hy
  have hη_supp : ∀ y : S, y ∉ Metric.closedBall (0 : S) (R0 + 1) → η y = 0 := fun y hy ↦
    ηb.zero_of_le_dist (by
      dsimp only [ηb]
      have hgt : R0 + 1 < ‖y‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
      simpa [dist_zero_right] using hgt.le)
  let seqLp : ℕ → Lp ℝ 1 (volume : Measure S) := fun n ↦ (hρS_int n).toL1 (ρS n)
  obtain ⟨C_mult, hC_mult_nn, hC_mult⟩ := velocityAvg_multiplier_integral_le hd hRv
  have hTB : TotallyBounded (Set.range seqLp) := by
    refine totallyBounded_of_approx fun ε hε ↦ ?_
    let lam : ℝ := 1 + Mψ * Mh / ε
    have hlam : 0 < lam :=
      add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (mul_nonneg hMψ hMh) hε.le)
    have hlam_ge : Mψ * Mh / ε ≤ lam := le_add_of_nonneg_left zero_le_one
    let W : ℕ → S → E → ℝ := fun n ↦ resolventTransportOp lam (G n)
    let U : ℕ → S → E → ℝ := fun n ↦ resolventSourceOp lam (H n)
    have hUG : ∀ n, Measurable (Function.uncurry (resolventSourceOp lam (G n))) ∧
        Integrable (Function.uncurry (resolventSourceOp lam (G n))) (volume.prod volume) ∧
        ∫ p : S × E, |resolventSourceOp lam (G n) p.1 p.2| ≤
          lam⁻¹ * ∫ p : S × E, |G n p.1 p.2| := fun n ↦
      resolvent_integrable_and_L1 hlam (hG_meas n) (hG_int n)
    have hUH : ∀ n, Measurable (Function.uncurry (U n)) ∧
        Integrable (Function.uncurry (U n)) (volume.prod volume) ∧
        ∫ p : S × E, |U n p.1 p.2| ≤ lam⁻¹ * ∫ p : S × E, |H n p.1 p.2| := fun n ↦
      resolvent_integrable_and_L1 hlam (hH_meas n) (hH_int n)
    have hW_meas : ∀ n, Measurable (Function.uncurry (W n)) := fun n ↦
      measurable_const.mul (hUG n).1
    have hW_int : ∀ n, Integrable (Function.uncurry (W n)) (volume.prod volume) := fun n ↦
      (hUG n).2.1.const_mul lam
    have hW_L1 : ∀ n, ∫ p : S × E, |W n p.1 p.2| ≤ Mg * volume.real K_S * volume.real B_v := by
      intro n
      have h1 : (∫ p : S × E, |W n p.1 p.2|) =
          lam * ∫ p : S × E, |resolventSourceOp lam (G n) p.1 p.2| := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun p ↦ by
          change |lam * resolventSourceOp lam (G n) p.1 p.2| = _
          rw [abs_mul, abs_of_pos hlam])
      rw [h1]
      calc lam * ∫ p : S × E, |resolventSourceOp lam (G n) p.1 p.2|
          ≤ lam * (lam⁻¹ * ∫ p : S × E, |G n p.1 p.2|) :=
            mul_le_mul_of_nonneg_left (hUG n).2.2 hlam.le
        _ = ∫ p : S × E, |G n p.1 p.2| := by rw [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]
        _ ≤ Mg * volume.real K_S * volume.real B_v := hG_L1 n
    have hU_L1 : ∀ n, ∫ p : S × E, |U n p.1 p.2| ≤ Mh / lam := fun n ↦
      (hUH n).2.2.trans (by
        rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left (hH_L1 n) (inv_nonneg.mpr hlam.le))
    have hsplit : ∀ n, ∀ᵐ p : S × E ∂(volume.prod volume),
        G n p.1 p.2 = W n p.1 p.2 + U n p.1 p.2 := fun n ↦
      resolvent_split_ae hlam (hg_meas n) (hh_meas n) (hg_bdd n) (hh_int n) (hchar n)
    let ρW : ℕ → S → ℝ := fun n y ↦ ∫ v, ψ v * W n y v
    let ρU : ℕ → S → ℝ := fun n y ↦ ∫ v, ψ v * U n y v
    have hρW_int : ∀ n, Integrable (ρW n) volume := fun n ↦
      (((hW_int n).norm.const_mul Mψ).mono'
        ((hψ_meas.comp measurable_snd).mul (hW_meas n)).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ by
          dsimp only [Pi.mul_apply, Function.comp_apply, Function.uncurry]
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hψ_bdd p.2) (abs_nonneg _))).integral_prod_left
    have hρU_int : ∀ n, Integrable (ρU n) volume := fun n ↦
      (((hUH n).2.1.norm.const_mul Mψ).mono'
        ((hψ_meas.comp measurable_snd).mul (hUH n).1).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ by
          dsimp only [Pi.mul_apply, Function.comp_apply, Function.uncurry]
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hψ_bdd p.2) (abs_nonneg _))).integral_prod_left
    have hρ_split : ∀ n, ρS n =ᵐ[volume] fun y ↦ η y * ρW n y + η y * ρU n y := fun n ↦ by
      have h1 := Measure.ae_ae_of_ae_prod (hsplit n)
      have h2 := (((hW_int n).norm.const_mul Mψ).mono'
        ((hψ_meas.comp measurable_snd).mul (hW_meas n)).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ by
          dsimp only [Pi.mul_apply, Function.comp_apply, Function.uncurry]
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hψ_bdd p.2) (abs_nonneg _))).prod_right_ae
      have h3 := (((hUH n).2.1.norm.const_mul Mψ).mono'
        ((hψ_meas.comp measurable_snd).mul (hUH n).1).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ by
          dsimp only [Pi.mul_apply, Function.comp_apply, Function.uncurry]
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hψ_bdd p.2) (abs_nonneg _))).prod_right_ae
      filter_upwards [h1, h2, h3] with y hy hWiy hUiy
      have hρ_eq : ρS n y = ρW n y + ρU n y := by
        dsimp only [ρS, ρW, ρU]
        rw [← integral_add (by simpa [Function.uncurry] using hWiy)
          (by simpa [Function.uncurry] using hUiy)]
        exact integral_congr_ae (hy.mono fun v hv ↦ by dsimp only; rw [hv, mul_add])
      by_cases hyK : y ∈ K_S
      · rw [hη_one y hyK, one_mul, one_mul, hρ_eq]
      · rw [hρS_supp n y hyK] at hρ_eq ⊢; rw [← mul_add, ← hρ_eq, mul_zero]
    have hηρU_L1 : ∀ n, ∫ y : S, |η y * ρU n y| ≤ ε := fun n ↦ by
      have hηρU_int : Integrable (fun y : S ↦ η y * ρU n y) volume :=
        (hρU_int n).norm.mono' (hη_cont.aestronglyMeasurable.mul (hρU_int n).aestronglyMeasurable)
          (Eventually.of_forall fun y ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hη_bdd y).1]
            exact mul_le_of_le_one_left (abs_nonneg _) (hη_bdd y).2)
      calc (∫ y : S, |η y * ρU n y|)
          ≤ ∫ y : S, |ρU n y| := integral_mono hηρU_int.abs (hρU_int n).abs fun y ↦ by
            rw [abs_mul, abs_of_nonneg (hη_bdd y).1]
            exact mul_le_of_le_one_left (abs_nonneg _) (hη_bdd y).2
        _ ≤ ∫ y : S, ∫ v : E, Mψ * |U n y v| := by
            refine integral_mono_ae (hρU_int n).abs
              ((hUH n).2.1.abs.const_mul Mψ).integral_prod_left
              (((hUH n).2.1.abs.const_mul Mψ).prod_right_ae.mono fun y hy ↦ ?_)
            calc |ρU n y| = ‖∫ v : E, ψ v * U n y v‖ := (Real.norm_eq_abs _).symm
              _ ≤ ∫ v : E, ‖ψ v * U n y v‖ := norm_integral_le_integral_norm _
              _ ≤ ∫ v : E, Mψ * |U n y v| := by
                  have hm_v : AEStronglyMeasurable (fun v : E ↦ ‖ψ v * U n y v‖) volume :=
                    (hψ_meas.aestronglyMeasurable.mul
                      ((hUH n).1.comp
                        (measurable_const.prodMk measurable_id)).aestronglyMeasurable).norm
                  refine integral_mono (hy.mono' hm_v (Eventually.of_forall fun v ↦ by
                    rw [norm_norm, Real.norm_eq_abs, abs_mul]
                    exact mul_le_mul_of_nonneg_right (hψ_bdd v) (abs_nonneg _))) hy fun v ↦ by
                    rw [Real.norm_eq_abs, abs_mul]
                    exact mul_le_mul_of_nonneg_right (hψ_bdd v) (abs_nonneg _)
        _ = Mψ * ∫ p : S × E, |U n p.1 p.2| := by
            have h1 := integral_prod (fun p : S × E ↦ Mψ * |U n p.1 p.2|)
              ((hUH n).2.1.abs.const_mul Mψ)
            rw [← h1, integral_const_mul, Measure.volume_eq_prod]
        _ ≤ Mψ * (Mh / lam) := mul_le_mul_of_nonneg_left (hU_L1 n) hMψ
        _ ≤ ε := by
            rw [mul_div_assoc', div_le_iff₀ hlam]
            have h1 := (div_le_iff₀ hε).mp hlam_ge; linarith
    have hW_supp_v : ∀ n y v, v ∉ B_v → W n y v = 0 := fun n y v hv ↦ by
      dsimp only [W]; rw [resolventTransportOp_def]
      have h0 : ∀ r : ℝ, Real.exp (-lam * r) * G n (y - r • spacetimeDir v) v = 0 := fun r ↦ by
        rw [hG_supp n _ v (Or.inr hv), mul_zero]
      simp_rw [h0]; simp
    have hW_bdd : ∀ n y v, |W n y v| ≤ Mg := fun n y v ↦ by
      have hexp_int : IntegrableOn (fun r : ℝ ↦ Real.exp (-lam * r)) (Set.Ioi 0) volume :=
        integrableOn_exp_mul_Ioi (by linarith) 0
      have hexp_val : ∫ r in Set.Ioi (0 : ℝ), Real.exp (-lam * r) = lam⁻¹ := by
        simpa [div_eq_mul_inv] using integral_exp_mul_Ioi (by linarith : -lam < 0) 0
      dsimp only [W]; rw [resolventTransportOp_def, abs_mul, abs_of_pos hlam]
      have hpt : ∀ r : ℝ, ‖Real.exp (-lam * r) * G n (y - r • spacetimeDir v) v‖ ≤
          Real.exp (-lam * r) * Mg := fun r ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (hg_bdd n _ _ _) (Real.exp_pos _).le
      have hm : AEStronglyMeasurable
          (fun r : ℝ ↦ ‖Real.exp (-lam * r) * G n (y - r • spacetimeDir v) v‖)
          (volume.restrict (Set.Ioi 0)) :=
        ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
          ((hG_meas n).comp ((measurable_const.sub (measurable_id.smul measurable_const)).prodMk
            measurable_const))).aestronglyMeasurable.norm
      have h1 : |∫ r in Set.Ioi (0 : ℝ), Real.exp (-lam * r) * G n (y - r • spacetimeDir v) v| ≤
          ∫ r in Set.Ioi (0 : ℝ), Real.exp (-lam * r) * Mg := by
        calc |∫ r in Set.Ioi (0 : ℝ), Real.exp (-lam * r) * G n (y - r • spacetimeDir v) v|
            = ‖∫ r in Set.Ioi (0 : ℝ), Real.exp (-lam * r) * G n (y - r • spacetimeDir v) v‖ :=
              (Real.norm_eq_abs _).symm
          _ ≤ ∫ r in Set.Ioi (0 : ℝ), ‖Real.exp (-lam * r) * G n (y - r • spacetimeDir v) v‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ r in Set.Ioi (0 : ℝ), Real.exp (-lam * r) * Mg :=
              integral_mono ((hexp_int.mul_const Mg).mono' hm
                (Eventually.of_forall fun r ↦ by rw [norm_norm]; exact hpt r))
                (hexp_int.mul_const Mg) hpt
      rw [integral_mul_const, hexp_val] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hlam.le
      rwa [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul] at h2
    let C_W1 : ℝ := Mψ * (Mg * volume.real K_S * volume.real B_v)
    let C_Winf : ℝ := Mψ * Mg * volume.real B_v
    have hρW_bdd : ∀ n y, |ρW n y| ≤ C_Winf := fun n y ↦ by
      have hsupp_eq : ρW n y = ∫ v in B_v, ψ v * W n y v := by
        dsimp only [ρW]; rw [← integral_indicator measurableSet_closedBall]
        exact integral_congr_ae (Eventually.of_forall fun v ↦ by
          by_cases hv : v ∈ B_v
          · rw [indicator_of_mem hv]
          · rw [indicator_of_notMem hv]; dsimp only; rw [hW_supp_v n y v hv, mul_zero])
      rw [hsupp_eq]
      have hpt : ∀ v : E, ‖ψ v * W n y v‖ ≤ Mψ * Mg := fun v ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hψ_bdd v) (hW_bdd n y v) (abs_nonneg _) hMψ
      have hc : IntegrableOn (fun _ : E ↦ Mψ * Mg) B_v volume :=
        integrableOn_const (hs := measure_closedBall_lt_top.ne)
      have hm : AEStronglyMeasurable (fun v : E ↦ ‖ψ v * W n y v‖) (volume.restrict B_v) :=
        (hψ_meas.aestronglyMeasurable.mul
          ((hW_meas n).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).norm
      have h1 : |∫ v in B_v, ψ v * W n y v| ≤ ∫ _ in B_v, Mψ * Mg :=
        ((Real.norm_eq_abs _).symm.le.trans (norm_integral_le_integral_norm _)).trans
          (integral_mono (hc.mono' hm (Eventually.of_forall fun v ↦ by rw [norm_norm]; exact hpt v))
            hc hpt)
      simpa [C_Winf, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using h1
    have hρW_L1 : ∀ n, ∫ y : S, |ρW n y| ≤ C_W1 := fun n ↦ by
      calc (∫ y : S, |ρW n y|)
          ≤ ∫ y : S, ∫ v : E, Mψ * |W n y v| := by
            refine integral_mono_ae (hρW_int n).abs
              ((hW_int n).abs.const_mul Mψ).integral_prod_left
              (((hW_int n).abs.const_mul Mψ).prod_right_ae.mono fun y hy ↦ ?_)
            calc |ρW n y| = ‖∫ v : E, ψ v * W n y v‖ := (Real.norm_eq_abs _).symm
              _ ≤ ∫ v : E, ‖ψ v * W n y v‖ := norm_integral_le_integral_norm _
              _ ≤ ∫ v : E, Mψ * |W n y v| := by
                  have hm_v : AEStronglyMeasurable (fun v : E ↦ ‖ψ v * W n y v‖) volume :=
                    (hψ_meas.aestronglyMeasurable.mul
                      ((hW_meas n).comp
                        (measurable_const.prodMk measurable_id)).aestronglyMeasurable).norm
                  refine integral_mono (hy.mono' hm_v (Eventually.of_forall fun v ↦ by
                    rw [norm_norm, Real.norm_eq_abs, abs_mul]
                    exact mul_le_mul_of_nonneg_right (hψ_bdd v) (abs_nonneg _))) hy fun v ↦ by
                    rw [Real.norm_eq_abs, abs_mul]
                    exact mul_le_mul_of_nonneg_right (hψ_bdd v) (abs_nonneg _)
        _ = Mψ * ∫ p : S × E, |W n p.1 p.2| := by
            have h1 := integral_prod (fun p : S × E ↦ Mψ * |W n p.1 p.2|)
              ((hW_int n).abs.const_mul Mψ)
            rw [← h1, integral_const_mul, Measure.volume_eq_prod]
        _ ≤ C_W1 := mul_le_mul_of_nonneg_left (hW_L1 n) hMψ
    have hρW_sq_int : ∀ n, Integrable (fun y : S ↦ (ρW n y) ^ 2) volume ∧
        ∫ y : S, (ρW n y) ^ 2 ≤ C_Winf * C_W1 := fun n ↦ by
      have hi : Integrable (fun y : S ↦ (ρW n y) ^ 2) volume :=
        ((hρW_int n).abs.const_mul C_Winf).mono'
          ((hρW_int n).aestronglyMeasurable.pow 2) (Eventually.of_forall fun y ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _), sq, ← abs_mul_abs_self]
            exact mul_le_mul_of_nonneg_right (hρW_bdd n y) (abs_nonneg _))
      refine ⟨hi, ?_⟩
      calc (∫ y : S, (ρW n y) ^ 2)
          ≤ ∫ y : S, C_Winf * |ρW n y| := integral_mono hi ((hρW_int n).abs.const_mul C_Winf)
            fun y ↦ by
              rw [sq, ← abs_mul_abs_self]
              exact mul_le_mul_of_nonneg_right (hρW_bdd n y) (abs_nonneg _)
        _ = C_Winf * ∫ y : S, |ρW n y| := integral_const_mul _ _
        _ ≤ C_Winf * C_W1 := mul_le_mul_of_nonneg_left (hρW_L1 n) (by positivity)
    have hρW_trans_L2 : ∀ ε₂ : ℝ, 0 < ε₂ → ∃ δ₂ : ℝ, 0 < δ₂ ∧
        ∀ n (a : S), ‖a‖ < δ₂ → ∫ y : S, (ρW n (y + a) - ρW n y) ^ 2 ≤ ε₂ := by
      intro ε₂ hε₂
      let C_G : ℝ := Mψ ^ 2 * (Mg ^ 2 * volume.real K_S * volume.real B_v) + 1
      have hC_G_pos : 0 < C_G := by positivity
      let M : ℝ := max 1 (8 * (C_mult + 1) * lam * C_G / ε₂)
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hM_tail : 4 * C_mult * (lam / M) * C_G ≤ ε₂ / 2 := by
        have h1 : 8 * (C_mult + 1) * lam * C_G ≤ M * ε₂ :=
          (div_le_iff₀ hε₂).mp (le_max_right _ _)
        rw [show 4 * C_mult * (lam / M) * C_G = (4 * C_mult * lam * C_G) / M by ring,
          div_le_iff₀ hM_pos]
        nlinarith [hlam, hC_G_pos, hC_mult_nn]
      let δ₂ : ℝ := Real.sqrt (ε₂ / (2 * ((2 * Real.pi * M) ^ 2 * (volume.real B_v + 1) * C_G)))
      have hδ₂_pos : 0 < δ₂ := Real.sqrt_pos.mpr (by positivity)
      refine ⟨δ₂, hδ₂_pos, fun n a ha ↦ ?_⟩
      have hL2 := velocityAvg_resolvent_L2_trans_le hlam hMψ hC_mult_nn hM_pos
        (hC_mult hlam) (hG_meas n) hψ_meas hψ_bdd (fun y v ↦ hg_bdd n _ _ _) (hG_supp n) a
      have ha_sq : ‖a‖ ^ 2 ≤
          ε₂ / (2 * ((2 * Real.pi * M) ^ 2 * (volume.real B_v + 1) * C_G)) := by
        have h1 := pow_le_pow_left₀ (norm_nonneg a) ha.le 2
        rwa [Real.sq_sqrt (by positivity)] at h1
      have hlow : (2 * Real.pi * ‖a‖ * M) ^ 2 * volume.real B_v * C_G ≤ ε₂ / 2 := by
        have h2 := (le_div_iff₀ (by positivity :
          0 < 2 * ((2 * Real.pi * M) ^ 2 * (volume.real B_v + 1) * C_G))).mp ha_sq
        have h3 : (2 * Real.pi * ‖a‖ * M) ^ 2 * volume.real B_v * C_G ≤
            ‖a‖ ^ 2 * ((2 * Real.pi * M) ^ 2 * (volume.real B_v + 1) * C_G) := by
          have : (2 * Real.pi * ‖a‖ * M) ^ 2 = ‖a‖ ^ 2 * (2 * Real.pi * M) ^ 2 := by ring
          rw [this]; nlinarith [sq_nonneg ‖a‖, sq_nonneg (2 * Real.pi * M), hC_G_pos]
        linarith
      have hCG_le : Mψ ^ 2 * (Mg ^ 2 * volume.real K_S * volume.real B_v) ≤ C_G := by
        dsimp only [C_G]; linarith
      calc (∫ y : S, (ρW n (y + a) - ρW n y) ^ 2)
          ≤ ((2 * Real.pi * ‖a‖ * M) ^ 2 * volume.real B_v + 4 * C_mult * (lam / M)) *
              (Mψ ^ 2 * (Mg ^ 2 * volume.real K_S * volume.real B_v)) := hL2
        _ ≤ ((2 * Real.pi * ‖a‖ * M) ^ 2 * volume.real B_v + 4 * C_mult * (lam / M)) * C_G :=
            mul_le_mul_of_nonneg_left hCG_le (by positivity)
        _ = (2 * Real.pi * ‖a‖ * M) ^ 2 * volume.real B_v * C_G +
              4 * C_mult * (lam / M) * C_G := by ring
        _ ≤ ε₂ / 2 + ε₂ / 2 := add_le_add hlow hM_tail
        _ = ε₂ := add_halves ε₂
    let ηρW : ℕ → S → ℝ := fun n y ↦ η y * ρW n y
    have hηρW_int : ∀ n, Integrable (ηρW n) volume := fun n ↦
      (hρW_int n).norm.mono' (hη_cont.aestronglyMeasurable.mul (hρW_int n).aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hη_bdd y).1]
          exact mul_le_of_le_one_left (abs_nonneg _) (hη_bdd y).2)
    let T_Lp : Set (Lp ℝ 1 (volume : Measure S)) :=
      Set.range fun n ↦ (hηρW_int n).toL1 (ηρW n)
    have hT_TB : TotallyBounded T_Lp :=
      totallyBounded_cutoff_resolventAvg (by positivity) (by positivity) hη_cont hη_bdd hη_supp
        hρW_int hρW_L1 hρW_sq_int hρW_trans_L2 hηρW_int
    refine ⟨T_Lp, hT_TB, fun x hx ↦ ?_⟩
    rcases hx with ⟨n, rfl⟩
    refine ⟨(hηρW_int n).toL1 (ηρW n), ⟨n, rfl⟩, ?_⟩
    rw [Lp.dist_def]
    have hdiff_ae : (⇑(seqLp n) - ⇑((hηρW_int n).toL1 (ηρW n))) =ᵐ[volume]
        fun y ↦ η y * ρU n y := by
      filter_upwards [(hρS_int n).coeFn_toL1, (hηρW_int n).coeFn_toL1, hρ_split n] with y h1 h2 h3
      change (seqLp n : S → ℝ) y - ((hηρW_int n).toL1 (ηρW n) : S → ℝ) y = η y * ρU n y
      rw [h1, h2, h3]; dsimp only [ηρW]; ring
    have hηρU_int : Integrable (fun y : S ↦ η y * ρU n y) volume :=
      (hρU_int n).norm.mono' (hη_cont.aestronglyMeasurable.mul (hρU_int n).aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hη_bdd y).1]
          exact mul_le_of_le_one_left (abs_nonneg _) (hη_bdd y).2)
    rw [eLpNorm_congr_ae hdiff_ae, eLpNorm_one_eq_lintegral_eNorm hηρU_int.aestronglyMeasurable]
    simp_rw [← ofReal_norm, Real.norm_eq_abs]
    rw [← ofReal_integral_eq_lintegral_ofReal hηρU_int.abs
      (Eventually.of_forall fun _ ↦ abs_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
    exact hηρU_L1 n
  have hcomp : IsCompact (closure (Set.range seqLp)) :=
    hTB.closure.isCompact_of_isClosed isClosed_closure
  obtain ⟨uLim, _, φ, hφ_mono, hφ_lim⟩ :=
    hcomp.tendsto_subseq (fun n ↦ subset_closure ⟨n, rfl⟩)
  let ρSLim : S → ℝ := (Lp.aestronglyMeasurable uLim).mk uLim
  have hρSLim_meas : Measurable ρSLim :=
    (Lp.aestronglyMeasurable uLim).stronglyMeasurable_mk.measurable
  have hρSLim_ae : (uLim : S → ℝ) =ᵐ[volume] ρSLim := (Lp.aestronglyMeasurable uLim).ae_eq_mk
  have hρSLim_int : Integrable ρSLim volume := (L1.integrable_coeFn uLim).congr hρSLim_ae
  let ρLim : ℝ × E → ℝ := fun p ↦ ρSLim (e p)
  refine ⟨φ, ρLim, hφ_mono, hρSLim_meas.comp e.measurable,
    (he_mp.integrable_comp_emb e.measurableEmbedding).mpr hρSLim_int, ?_⟩
  refine (tendsto_iff_dist_tendsto_zero.mp hφ_lim).congr fun k ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Lp.dist_def]
  have hsub_ae : (⇑(seqLp (φ k)) - ⇑uLim) =ᵐ[volume] fun y ↦ ρS (φ k) y - ρSLim y := by
    filter_upwards [(hρS_int (φ k)).coeFn_toL1, hρSLim_ae] with y h1 h2
    change (seqLp (φ k) : S → ℝ) y - (uLim : S → ℝ) y = ρS (φ k) y - ρSLim y
    rw [h1, h2]
  have hsub_int : Integrable (fun y : S ↦ ρS (φ k) y - ρSLim y) volume :=
    (hρS_int (φ k)).sub hρSLim_int
  rw [eLpNorm_congr_ae hsub_ae,
    eLpNorm_one_eq_lintegral_eNorm hsub_int.aestronglyMeasurable]
  simp_rw [← ofReal_norm, Real.norm_eq_abs]
  rw [← ofReal_integral_eq_lintegral_ofReal hsub_int.abs
    (Eventually.of_forall fun _ ↦ abs_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
  have hcomp_e := he_mp.integral_comp e.measurableEmbedding (fun y : S ↦ |ρS (φ k) y - ρSLim y|)
  simpa [Function.comp_def, ρS, ρLim, G, e] using hcomp_e.symm

/-- Full-sequence strong $L^1(\mathbb{R} \times \mathbb{R}^d)$ convergence of velocity averages
$\int \psi(v) g_n(t, x, v)\,dv \to \int \psi(v) g_{\mathrm{lim}}(t, x, v)\,dv$ for uniformly
bounded, compactly supported characteristic solutions of $(\partial_t + v \cdot \nabla_x) g_n = h_n$
with uniformly $L^1$-bounded sources $h_n$ when $g_n \rightharpoonup g_{\mathrm{lim}}$ weakly in
$L^1$. -/
theorem tendsto_L1_velocityAvg_of_tendstoWeakL1 {d : ℕ} (hd : 1 ≤ d)
    {T Rx Rv Mg Mh Mψ : ℝ} (hT : 0 < T) (hRx : 0 < Rx) (hRv : 0 < Rv)
    (hMg : 0 ≤ Mg) (hMh : 0 ≤ Mh) (hMψ : 0 ≤ Mψ)
    {g h : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {gLim : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : ∀ n, Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)) ↦ g n q.1 q.2.1 q.2.2))
    (hh_meas : ∀ n, Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)) ↦ h n q.1 q.2.1 q.2.2))
    (hgLim_meas : Measurable gLim) (hgLim_int : Integrable gLim volume)
    (hg_weak : TendstoWeakL1 volume (fun n (q : ℝ × (EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d))) ↦ g n q.1 q.2.1 q.2.2) gLim)
    (hψ_meas : Measurable ψ) (hψ_bdd : ∀ v, |ψ v| ≤ Mψ)
    (hg_bdd : ∀ n t x v, |g n t x v| ≤ Mg)
    (hg_supp : ∀ n t x v, (t ∉ Set.Ioo 0 T ∨ Rx < ‖x‖ ∨ Rv < ‖v‖) → g n t x v = 0)
    (hh_int : ∀ n, Integrable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)) ↦ h n q.1 q.2.1 q.2.2) volume)
    (hh_L1 : ∀ n, ∫ q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
        |h n q.1 q.2.1 q.2.2| ≤ Mh)
    (hchar : ∀ n, ∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ∂volume,
        ∀ t₁ t₂ : ℝ, g n t₂ (p.1 + t₂ • p.2) p.2 - g n t₁ (p.1 + t₁ • p.2) p.2 =
          ∫ s in t₁..t₂, h n s (p.1 + s • p.2) p.2) :
    Tendsto (fun n ↦ ∫ p : ℝ × EuclideanSpace ℝ (Fin d),
        |(∫ v, ψ v * g n p.1 p.2 v) - ∫ v, ψ v * gLim (p.1, p.2, v)|) atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin d)
  let ρ : ℕ → ℝ × E → ℝ := fun n p ↦ ∫ v, ψ v * g n p.1 p.2 v
  let ρLim : ℝ × E → ℝ := fun p ↦ ∫ v, ψ v * gLim (p.1, p.2, v)
  let eA : ((ℝ × E) × E) ≃ᵐ (ℝ × (E × E)) := MeasurableEquiv.prodAssoc
  have heA_mp : MeasurePreserving eA (volume.prod volume) volume := by
    simpa only [Measure.volume_eq_prod] using measurePreserving_prodAssoc
      (volume : Measure ℝ) (volume : Measure E) (volume : Measure E)
  have hg_int_all : ∀ n, Integrable (fun r : (ℝ × E) × E ↦ g n r.1.1 r.1.2 r.2)
      (volume.prod volume) := fun n ↦ by
    let K : Set ((ℝ × E) × E) := (Set.Ioo 0 T ×ˢ Metric.closedBall 0 Rx) ×ˢ Metric.closedBall 0 Rv
    have hK_fin : (volume.prod volume : Measure ((ℝ × E) × E)) K < ∞ := by
      rw [Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top)
        measure_closedBall_lt_top
    exact ((integrableOn_const (C := Mg) (hs := hK_fin.ne)).integrable_indicator
      ((measurableSet_Ioo.prod measurableSet_closedBall).prod measurableSet_closedBall)).mono'
      ((hg_meas n).comp eA.measurable).aestronglyMeasurable (Eventually.of_forall fun r ↦ by
        by_cases hr : r ∈ K
        · rw [indicator_of_mem hr, Real.norm_eq_abs]; exact hg_bdd _ _ _ _
        · rw [indicator_of_notMem hr, Real.norm_eq_abs]
          have : r.1.1 ∉ Set.Ioo 0 T ∨ Rx < ‖r.1.2‖ ∨ Rv < ‖r.2‖ := by
            by_contra hc; push Not at hc
            exact hr ⟨⟨hc.1, by simpa [Metric.mem_closedBall, dist_zero_right] using hc.2.1⟩,
              by simpa [Metric.mem_closedBall, dist_zero_right] using hc.2.2⟩
          rw [hg_supp _ _ _ _ this, abs_zero])
  have hρLim_int : Integrable ρLim volume :=
    (((heA_mp.integrable_comp_emb eA.measurableEmbedding).mpr hgLim_int).norm.const_mul Mψ).mono'
      ((hψ_meas.comp measurable_snd).mul (hgLim_meas.comp eA.measurable)).aestronglyMeasurable
      (Eventually.of_forall fun r ↦ by
        dsimp only [Pi.mul_apply, Function.comp_apply]
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hψ_bdd r.2) (abs_nonneg _)) |>.integral_prod_left
  rw [Metric.tendsto_atTop]
  by_contra hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hex : ∀ N : ℕ, ∃ n ≥ N, ε ≤ ∫ p : ℝ × E, |ρ n p - ρLim p| := fun N ↦ by
    obtain ⟨n, hn, hge⟩ := hfreq N
    refine ⟨n, hn, ?_⟩
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hge
  let α : ℕ → ℕ := Nat.rec (Classical.choose (hex 0))
    fun _ prev ↦ Classical.choose (hex (prev + 1))
  have hα_mono : StrictMono α := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (Classical.choose_spec (hex (α k + 1))).1
  have hα_ge : ∀ k : ℕ, ε ≤ ∫ p : ℝ × E, |ρ (α k) p - ρLim p| := fun k ↦ by
    cases k with
    | zero => exact (Classical.choose_spec (hex 0)).2
    | succ k => exact (Classical.choose_spec (hex (α k + 1))).2
  obtain ⟨β, ρ', hβ_mono, hρ'_meas, hρ'_int, hρ'_lim⟩ :=
    exists_subseq_tendsto_L1_velocityAvg hd hT hRx hRv hMg hMh hMψ
      (fun k ↦ hg_meas (α k)) (fun k ↦ hh_meas (α k)) hψ_meas hψ_bdd
      (fun k ↦ hg_bdd (α k)) (fun k ↦ hg_supp (α k))
      (fun k ↦ hh_int (α k)) (fun k ↦ hh_L1 (α k)) (fun k ↦ hchar (α k))
  let w : ℝ × E → ℝ := fun p ↦ if ρ' p ≤ ρLim p then -1 else 1
  have hw_meas : Measurable w :=
    Measurable.ite (measurableSet_le hρ'_meas
      (((hψ_meas.comp measurable_snd).mul
        (hgLim_meas.comp eA.measurable)).stronglyMeasurable.integral_prod_right.measurable))
      measurable_const measurable_const
  have hw_bdd : ∀ p, |w p| ≤ 1 := fun p ↦ by dsimp only [w]; split_ifs <;> norm_num
  have hlim1 : Tendsto (fun j ↦ ∫ p : ℝ × E, w p * ρ (α (β j)) p) atTop
      (𝓝 (∫ p : ℝ × E, w p * ρ' p)) := by
    rw [Metric.tendsto_atTop]; intro δ hδ
    obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hρ'_lim) δ hδ
    refine ⟨J, fun j hj ↦ ?_⟩
    have hρj_int : Integrable (ρ (α (β j))) volume :=
      (((hg_int_all (α (β j))).norm.const_mul Mψ).mono'
        ((hψ_meas.comp measurable_snd).mul
          ((hg_meas (α (β j))).comp eA.measurable)).aestronglyMeasurable
        (Eventually.of_forall fun r ↦ by
          dsimp only [Pi.mul_apply, Function.comp_apply]
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hψ_bdd r.2) (abs_nonneg _))).integral_prod_left
    have hi1 : Integrable (fun p : ℝ × E ↦ w p * ρ (α (β j)) p) volume :=
      hρj_int.norm.mono' (hw_meas.aestronglyMeasurable.mul hρj_int.aestronglyMeasurable)
        (Eventually.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hw_bdd p))
    have hi2 : Integrable (fun p : ℝ × E ↦ w p * ρ' p) volume :=
      hρ'_int.norm.mono' (hw_meas.aestronglyMeasurable.mul hρ'_int.aestronglyMeasurable)
        (Eventually.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hw_bdd p))
    rw [Real.dist_eq, ← integral_sub hi1 hi2]
    have hbound : |∫ p : ℝ × E, (w p * ρ (α (β j)) p - w p * ρ' p)| ≤
        ∫ p : ℝ × E, |ρ (α (β j)) p - ρ' p| := by
      calc |∫ p : ℝ × E, (w p * ρ (α (β j)) p - w p * ρ' p)|
          = ‖∫ p : ℝ × E, (w p * ρ (α (β j)) p - w p * ρ' p)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ p : ℝ × E, ‖w p * ρ (α (β j)) p - w p * ρ' p‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ p : ℝ × E, |ρ (α (β j)) p - ρ' p| :=
            integral_mono (hi1.sub hi2).norm (hρj_int.sub hρ'_int).abs fun p ↦ by
              rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
              exact mul_le_of_le_one_left (abs_nonneg _) (hw_bdd p)
    have hJ' := hJ j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hJ'
    exact hbound.trans_lt hJ'
  have hlim2 : Tendsto (fun j ↦ ∫ p : ℝ × E, w p * ρ (α (β j)) p) atTop
      (𝓝 (∫ p : ℝ × E, w p * ρLim p)) := by
    have htest := (hg_weak.2.2 (fun q ↦ w (q.1, q.2.1) * ψ q.2.2)
      ((hw_meas.comp (measurable_fst.prodMk measurable_snd.fst)).mul
        (hψ_meas.comp measurable_snd.snd)).aestronglyMeasurable
      ⟨Mψ, Eventually.of_forall fun q ↦ by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hw_bdd _)).trans (hψ_bdd _)⟩).comp
      (hα_mono.comp hβ_mono).tendsto_atTop
    have heq_rhs : (∫ q : ℝ × (E × E), gLim q * (w (q.1, q.2.1) * ψ q.2.2)) =
        ∫ p : ℝ × E, w p * ρLim p := by
      have h1 : Integrable (fun r : (ℝ × E) × E ↦ gLim (eA r) * (w r.1 * ψ r.2))
          (volume.prod volume) :=
        (((heA_mp.integrable_comp_emb eA.measurableEmbedding).mpr
          hgLim_int).norm.const_mul Mψ).mono'
          ((hgLim_meas.comp eA.measurable).mul
            ((hw_meas.comp measurable_fst).mul (hψ_meas.comp measurable_snd))).aestronglyMeasurable
          (Eventually.of_forall fun r ↦ by
            dsimp only [Pi.mul_apply, Function.comp_apply]
            rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs, mul_comm Mψ]
            exact mul_le_mul_of_nonneg_left
              ((mul_le_of_le_one_left (abs_nonneg _) (hw_bdd _)).trans (hψ_bdd _)) (abs_nonneg _))
      rw [← heA_mp.integral_comp eA.measurableEmbedding]
      change (∫ r : (ℝ × E) × E, gLim (eA r) * (w r.1 * ψ r.2) ∂volume.prod volume) = _
      rw [integral_prod _ h1]
      exact integral_congr_ae (Eventually.of_forall fun p ↦ by
        dsimp only
        have hrew : (fun v : E ↦ gLim (eA (p, v)) * (w p * ψ v)) =
            fun v ↦ w p * (ψ v * gLim (p.1, (p.2, v))) := funext fun v ↦ by
          change gLim (p.1, (p.2, v)) * (w p * ψ v) = w p * (ψ v * gLim (p.1, (p.2, v))); ring
        rw [hrew, integral_const_mul])
    rw [heq_rhs] at htest
    refine htest.congr fun j ↦ ?_
    have h1 : Integrable (fun r : (ℝ × E) × E ↦ g (α (β j)) r.1.1 r.1.2 r.2 * (w r.1 * ψ r.2))
        (volume.prod volume) :=
      ((hg_int_all (α (β j))).norm.const_mul Mψ).mono'
        (((hg_meas (α (β j))).comp eA.measurable).mul
          ((hw_meas.comp measurable_fst).mul (hψ_meas.comp measurable_snd))).aestronglyMeasurable
        (Eventually.of_forall fun r ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs, mul_comm Mψ]
          exact mul_le_mul_of_nonneg_left
            ((mul_le_of_le_one_left (abs_nonneg _) (hw_bdd _)).trans (hψ_bdd _)) (abs_nonneg _))
    dsimp only [Function.comp_apply]
    rw [← heA_mp.integral_comp eA.measurableEmbedding]
    change (∫ r : (ℝ × E) × E,
      g (α (β j)) r.1.1 r.1.2 r.2 * (w r.1 * ψ r.2) ∂volume.prod volume) = _
    rw [integral_prod _ h1]
    exact integral_congr_ae (Eventually.of_forall fun p ↦ by
      dsimp only
      have hrew : (fun v : E ↦ g (α (β j)) p.1 p.2 v * (w p * ψ v)) =
          fun v ↦ w p * (ψ v * g (α (β j)) p.1 p.2 v) := funext fun v ↦ by ring
      rw [hrew, integral_const_mul])
  have heq_int : ∫ p : ℝ × E, w p * ρ' p = ∫ p : ℝ × E, w p * ρLim p :=
    tendsto_nhds_unique hlim1 hlim2
  have habs_zero : ∫ p : ℝ × E, |ρ' p - ρLim p| = 0 := by
    have hi1 : Integrable (fun p : ℝ × E ↦ w p * ρ' p) volume :=
      hρ'_int.norm.mono' (hw_meas.aestronglyMeasurable.mul hρ'_int.aestronglyMeasurable)
        (Eventually.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hw_bdd p))
    have hi2 : Integrable (fun p : ℝ × E ↦ w p * ρLim p) volume :=
      hρLim_int.norm.mono' (hw_meas.aestronglyMeasurable.mul hρLim_int.aestronglyMeasurable)
        (Eventually.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hw_bdd p))
    have hdiff : ∫ p : ℝ × E, (w p * ρ' p - w p * ρLim p) = 0 := by
      rw [integral_sub hi1 hi2, heq_int, sub_self]
    refine (hdiff.symm.trans (integral_congr_ae (Eventually.of_forall fun p ↦ ?_))).symm
    dsimp only [w]; split_ifs with hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)]; ring
    · push Not at hle; rw [abs_of_pos (sub_pos.mpr hle)]; ring
  have hae_eq : ρ' =ᵐ[volume] ρLim :=
    ((integral_eq_zero_iff_of_nonneg (fun p ↦ abs_nonneg (ρ' p - ρLim p))
      (hρ'_int.sub hρLim_int).abs).mp habs_zero).mono fun p hp ↦ sub_eq_zero.mp (abs_eq_zero.mp hp)
  have hcontra : Tendsto (fun j ↦ ∫ p : ℝ × E, |ρ (α (β j)) p - ρLim p|) atTop (𝓝 0) :=
    hρ'_lim.congr fun j ↦ integral_congr_ae (hae_eq.mono fun p hp ↦ by dsimp only [ρ]; rw [hp])
  obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hcontra) ε hε
  have hJ0 := hJ J le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hJ0
  linarith [hα_ge (β J)]

end VelocityAveragingCompactness

end MeasureTheory
