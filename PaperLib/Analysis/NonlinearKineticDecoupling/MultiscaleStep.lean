module

public import PaperLib.Analysis.NonlinearKineticDecoupling.BallInflation
public import PaperLib.Analysis.NonlinearKineticDecoupling.DyadicGrouping

/-!
# Multiscale Ball-Inflation Iteration for Paraboloid Decoupling

This module implements Bourgain–Demeter's $s$-step multiscale ball-inflation iteration for
$\nu$-transverse families of paraboloid ball caps:
- Weight-exponent ladder `multiscaleWeightExp`, top exponent `multiscaleTopWeightExp`, and
  multilinear exponent `multiscaleExponent`;
- `multilinear_multiscale_bound`: given global critical decoupling at exponent $\gamma$, proves
  the multilinear $L^{p_c}$ bound at scale $r_*$ with improved exponent
  $\gamma_{\mathrm{mult}} = \frac{d}{2^{s+2}} + \frac{s\varepsilon_1}{2^{s+1}} +
  \left(1 - \frac{s+2}{2^{s+1}}\right)\gamma$.
-/

@[expose] public section

open MeasureTheory Filter Complex ContinuousLinearMap FourierTransform
open PaperLib.Analysis.NonlinearKineticDecoupling
open scoped ENNReal NNReal SchwartzMap Convolution RealInnerProductSpace Real ContDiff

namespace MeasureTheory

section MultiscaleIteration

/-- Weight-exponent ladder for the `s`-step multiscale iteration:
`E(k) = (d + 1) + (s - k) * (2 d + 2)`. -/
def multiscaleWeightExp (d s k : ℕ) : ℝ :=
  ((d : ℝ) + 1) + ((s - k : ℕ) : ℝ) * (2 * (d : ℝ) + 2)

@[simp] lemma multiscaleWeightExp_self (d s : ℕ) :
    multiscaleWeightExp d s s = (d : ℝ) + 1 := by
  simp [multiscaleWeightExp]

lemma multiscaleWeightExp_gt_d (d s k : ℕ) : (d : ℝ) < multiscaleWeightExp d s k := by
  unfold multiscaleWeightExp
  have h1 : (0 : ℝ) ≤ ((s - k : ℕ) : ℝ) * (2 * (d : ℝ) + 2) := by positivity
  linarith

lemma multiscaleWeightExp_step {d s k : ℕ} (hk : k < s) :
    multiscaleWeightExp d s k = multiscaleWeightExp d s (k + 1) + 2 * (d : ℝ) + 2 := by
  unfold multiscaleWeightExp
  have hsub : s - k = (s - (k + 1)) + 1 := by omega
  rw [hsub]
  push_cast
  ring

/-- Top weight exponent fed into the initial Bernstein step before multiscale iteration. -/
noncomputable def multiscaleTopWeightExp (d s : ℕ) : ℝ :=
  (d : ℝ) + paraboloidCriticalReal d * multiscaleWeightExp d s 0 / 2 + 1

lemma multiscaleTopWeightExp_gt_d {d : ℕ} (hd : 2 ≤ d) (s : ℕ) :
    (d : ℝ) < multiscaleTopWeightExp d s := by
  unfold multiscaleTopWeightExp
  have hpc : 0 < paraboloidCriticalReal d := by linarith [paraboloidCriticalReal_gt_two hd]
  have hE0 : 0 < multiscaleWeightExp d s 0 := by
    linarith [multiscaleWeightExp_gt_d d s 0, Nat.cast_nonneg (α := ℝ) d]
  nlinarith

/-- Multilinear decoupling exponent achieved by `s` ball-inflation steps from exponent `γ`. -/
noncomputable def multiscaleExponent (d s : ℕ) (ε₁ γ : ℝ) : ℝ :=
  (d : ℝ) / (2 : ℝ) ^ (s + 2) + (s : ℝ) * ε₁ / (2 : ℝ) ^ (s + 1) +
    (1 - ((s : ℝ) + 2) / (2 : ℝ) ^ (s + 1)) * γ

lemma multiscaleExponent_nonneg (d s : ℕ) {ε₁ γ : ℝ} (hε₁ : 0 ≤ ε₁) (hγ : 0 ≤ γ) :
    0 ≤ multiscaleExponent d s ε₁ γ := by
  unfold multiscaleExponent
  have hle : (s : ℝ) + 2 ≤ (2 : ℝ) ^ (s + 1) := by
    induction s with
    | zero => norm_num
    | succ n ih =>
      push_cast
      rw [pow_succ]
      have h2n : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
  have hcoeff : 0 ≤ 1 - ((s : ℝ) + 2) / (2 : ℝ) ^ (s + 1) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    exact hle
  have h1 : 0 ≤ (d : ℝ) / (2 : ℝ) ^ (s + 2) := by positivity
  have h2 : 0 ≤ (s : ℝ) * ε₁ / (2 : ℝ) ^ (s + 1) := by positivity
  have h3 : 0 ≤ (1 - ((s : ℝ) + 2) / (2 : ℝ) ^ (s + 1)) * γ := mul_nonneg hcoeff hγ
  linarith

/-- Sum of `paraboloidBallCap` functions over a subset of `S` with `‖c‖ ≤ 1` has Fourier support
contained in `closedBall 0 6`. -/
private lemma tsupport_fourier_sum_subset_closedBall_six {d : ℕ} (hd : 2 ≤ d)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (S : Finset (EuclideanSpace ℝ (Fin (d - 1)))) (hS : ∀ c ∈ S, ‖c‖ ≤ 1)
    (f : EuclideanSpace ℝ (Fin (d - 1)) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (hf : ∀ c ∈ S, tsupport ((𝓕 (f c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
        EuclideanSpace ℝ (Fin d) → ℂ) ⊆ paraboloidBallCap d c δ) :
    tsupport ((𝓕 (∑ c ∈ S, f c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
        EuclideanSpace ℝ (Fin d) → ℂ) ⊆ Metric.closedBall 0 6 := by
  have hd0 : 0 < d := by omega
  have hcap_sub : ∀ c ∈ S, paraboloidBallCap d c δ ⊆ Metric.closedBall 0 6 := by
    intro c hc ξ hξ
    rw [Metric.mem_closedBall, dist_zero_right]
    have hinit : ‖euclidInit ξ‖ ≤ 2 := by
      have h1 : ‖euclidInit ξ - c‖ ≤ 1 :=
        hξ.1.trans (Real.rpow_le_one hδ0.le hδ1 (by norm_num))
      calc ‖euclidInit ξ‖ = ‖(euclidInit ξ - c) + c‖ := by abel_nf
        _ ≤ ‖euclidInit ξ - c‖ + ‖c‖ := norm_add_le _ _
        _ ≤ 1 + 1 := add_le_add h1 (hS c hc)
        _ = 2 := by norm_num
    have hlast : |euclidLast ξ| ≤ 5 := by
      have h2 : |euclidLast ξ - ‖euclidInit ξ‖ ^ 2| ≤ 1 := hξ.2.trans hδ1
      have hsq : ‖euclidInit ξ‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (euclidInit ξ)]
      rw [abs_le] at h2 ⊢
      constructor <;> nlinarith [sq_nonneg ‖euclidInit ξ‖]
    have hnorm_sq : ‖ξ‖ ^ 2 = ‖euclidInit ξ‖ ^ 2 + (euclidLast ξ) ^ 2 :=
      norm_sq_eq_euclidInit_add_last hd0 ξ
    have hle36 : ‖ξ‖ ^ 2 ≤ 6 ^ 2 := by
      have h1 : ‖euclidInit ξ‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (euclidInit ξ)]
      have h2 : (euclidLast ξ) ^ 2 ≤ 25 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (euclidLast ξ)]
      linarith
    nlinarith [norm_nonneg ξ]
  refine closure_minimal (fun ξ hξ ↦ ?_) Metric.isClosed_closedBall
  rw [Function.mem_support] at hξ
  have hFsum : ((𝓕 (∑ c ∈ S, f c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
      EuclideanSpace ℝ (Fin d) → ℂ) ξ =
      ∑ c ∈ S, ((𝓕 (f c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
        EuclideanSpace ℝ (Fin d) → ℂ) ξ := by
    rw [← SchwartzMap.fourierTransformCLM_apply ℂ, map_sum]; simp
  rw [hFsum] at hξ
  obtain ⟨c, hc, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hξ
  exact hcap_sub c hc (hf c hc (subset_tsupport _ hne))

/-- Fourier support of a dyadic-cell packet at level `dyadicLevel d ρ` sits inside
`paraboloidBallCap d c₀ ρ` whenever `δ ≤ ρ` and `δ^{1/2} ≤ (1/2) ρ^{1/2}`. -/
private lemma tsupport_fourier_cell_subset_cap {d : ℕ} (hd : 2 ≤ d)
    {δ ρ : ℝ} (hδ0 : 0 < δ) (hδρ : δ ≤ ρ)
    (hsqrt : δ ^ (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ))
    (c₀ : EuclideanSpace ℝ (Fin (d - 1)))
    (A : Finset (EuclideanSpace ℝ (Fin (d - 1))))
    (hA : ∀ c ∈ A, dyadicCell (dyadicLevel d ρ) c = dyadicCell (dyadicLevel d ρ) c₀)
    (f : EuclideanSpace ℝ (Fin (d - 1)) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (hf : ∀ c ∈ A, tsupport ((𝓕 (f c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
        EuclideanSpace ℝ (Fin d) → ℂ) ⊆ paraboloidBallCap d c δ) :
    tsupport ((𝓕 (∑ c ∈ A, f c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
        EuclideanSpace ℝ (Fin d) → ℂ) ⊆ paraboloidBallCap d c₀ ρ := by
  have hρ0 : 0 < ρ := lt_of_lt_of_le hδ0 hδρ
  have hd0 : 0 < d := by omega
  have hcl : IsClosed (paraboloidBallCap d c₀ ρ) := by
    have hinit : Continuous (euclidInit : EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin (d - 1))) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ _)
    have hlast : Continuous (euclidLast : EuclideanSpace ℝ (Fin d) → ℝ) := by
      have heq : (euclidLast : EuclideanSpace ℝ (Fin d) → ℝ) =
          fun ξ ↦ ξ ⟨d - 1, Nat.sub_lt hd0 Nat.one_pos⟩ := funext (euclidLast_of_pos hd0)
      rw [heq]
      exact PiLp.continuous_apply 2 _ _
    have h1 : IsClosed {ξ : EuclideanSpace ℝ (Fin d) | ‖euclidInit ξ - c₀‖ ≤ ρ ^ (1 / 2 : ℝ)} :=
      isClosed_le (continuous_norm.comp (hinit.sub continuous_const)) continuous_const
    have h2 : IsClosed {ξ : EuclideanSpace ℝ (Fin d) |
        |euclidLast ξ - ‖euclidInit ξ‖ ^ 2| ≤ ρ} :=
      isClosed_le (continuous_abs.comp (hlast.sub ((continuous_norm.comp hinit).pow 2)))
        continuous_const
    exact h1.inter h2
  refine closure_minimal (fun ξ hξ ↦ ?_) hcl
  rw [Function.mem_support] at hξ
  have hFsum : ((𝓕 (∑ c ∈ A, f c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
      EuclideanSpace ℝ (Fin d) → ℂ) ξ =
      ∑ c ∈ A, ((𝓕 (f c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
        EuclideanSpace ℝ (Fin d) → ℂ) ξ := by
    rw [← SchwartzMap.fourierTransformCLM_apply ℂ, map_sum]; simp
  rw [hFsum] at hξ
  obtain ⟨c, hc, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hξ
  have hξc := hf c hc (subset_tsupport _ hne)
  have hcc0 : ‖c - c₀‖ ≤ (1 / 4 : ℝ) * ρ ^ (1 / 2 : ℝ) := by
    have h1 := dyadicCell_dist_le (hA c hc)
    have h2 := two_rpow_neg_dyadicLevel_le (by omega : 1 ≤ d) hρ0
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd0
    have hdm1 : ((d - 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ (d : ℝ) ^ (1 / 2 : ℝ) := by
      refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by norm_num)
      exact_mod_cast Nat.sub_le d 1
    calc ‖c - c₀‖
        ≤ ((d - 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(dyadicLevel d ρ : ℝ)) := h1
      _ ≤ (d : ℝ) ^ (1 / 2 : ℝ) * ((1 / (4 * (d : ℝ) ^ (1 / 2 : ℝ))) * ρ ^ (1 / 2 : ℝ)) :=
          mul_le_mul hdm1 h2 (by positivity) (by positivity)
      _ = (1 / 4 : ℝ) * ρ ^ (1 / 2 : ℝ) := by
          field_simp [show (d : ℝ) ^ (1 / 2 : ℝ) ≠ 0 by positivity]
  constructor
  · have htri : ‖euclidInit ξ - c₀‖ ≤ ‖euclidInit ξ - c‖ + ‖c - c₀‖ := by
      have heq : euclidInit ξ - c₀ = (euclidInit ξ - c) + (c - c₀) := by abel
      rw [heq]; exact norm_add_le _ _
    have hρ_nn : 0 ≤ ρ ^ (1 / 2 : ℝ) := by positivity
    linarith [hξc.1]
  · exact hξc.2.trans hδρ

/-- Raising the local average exponent `q₁ ≤ q₂` in `multilinearAvgNorm` incurs a factor of
`polyWeightMass d E ^ (1 / q₁ - 1 / q₂)`. -/
private lemma multilinearAvgNorm_le_of_le {d : ℕ} (hd : 2 ≤ d)
    {q₁ q₂ r E M : ℝ} (hq₁ : 0 < q₁) (h12 : q₁ ≤ q₂) (hr : 0 < r)
    (hMass : polyWeightMass d E ^ (1 / q₁ - 1 / q₂) ≤ ENNReal.ofReal M)
    (T : Fin d → Finset (EuclideanSpace ℝ (Fin (d - 1))))
    (F : Fin d → EuclideanSpace ℝ (Fin (d - 1)) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    multilinearAvgNorm q₁ r E T (fun j c ↦ (F j c : EuclideanSpace ℝ (Fin d) → ℂ)) ≤
      ENNReal.ofReal M *
        multilinearAvgNorm q₂ r E T (fun j c ↦ (F j c : EuclideanSpace ℝ (Fin d) → ℂ)) := by
  set pc : ℝ := paraboloidCriticalReal d
  have hd0 : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd0
  have hpc0 : 0 < pc := by linarith [paraboloidCriticalReal_gt_two hd]
  simp only [multilinearAvgNorm_def]
  have hpt : ∀ x,
      ∏ j : Fin d, finsetL2Norm (T j) (fun c ↦ weightedAvgLp q₁ r E (F j c) x) ^ (pc / (d : ℝ)) ≤
        ENNReal.ofReal M ^ pc *
          ∏ j : Fin d, finsetL2Norm (T j)
            (fun c ↦ weightedAvgLp q₂ r E (F j c) x) ^ (pc / (d : ℝ)) := fun x ↦ by
    calc ∏ j : Fin d, finsetL2Norm (T j) (fun c ↦ weightedAvgLp q₁ r E (F j c) x) ^ (pc / (d : ℝ))
        ≤ ∏ j : Fin d, (ENNReal.ofReal M *
            finsetL2Norm (T j) (fun c ↦ weightedAvgLp q₂ r E (F j c) x)) ^ (pc / (d : ℝ)) := by
          refine Finset.prod_le_prod fun j _ ↦ ENNReal.rpow_le_rpow ?_ (by positivity)
          rw [← finsetL2Norm_const_mul]
          refine finsetL2Norm_mono fun c _ ↦ ?_
          exact (weightedAvgLp_le_of_le hq₁ h12 hr (F j c).continuous.eNorm.aemeasurable x).trans
            (mul_le_mul_left hMass _)
      _ = (∏ _j : Fin d, ENNReal.ofReal M ^ (pc / (d : ℝ))) *
            ∏ j : Fin d, finsetL2Norm (T j)
              (fun c ↦ weightedAvgLp q₂ r E (F j c) x) ^ (pc / (d : ℝ)) := by
          have hpcd : 0 ≤ pc / (d : ℝ) := by positivity
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hpcd]
          exact Finset.prod_mul_distrib
      _ = ENNReal.ofReal M ^ pc * _ := by
          congr 1
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.rpow_natCast,
            ← ENNReal.rpow_mul, div_mul_cancel₀ pc hd_pos.ne']
  calc (∫⁻ x, ∏ j : Fin d, finsetL2Norm (T j)
          (fun c ↦ weightedAvgLp q₁ r E (F j c) x) ^ (pc / (d : ℝ))) ^ (1 / pc)
      ≤ (∫⁻ x, ENNReal.ofReal M ^ pc *
          ∏ j : Fin d, finsetL2Norm (T j)
            (fun c ↦ weightedAvgLp q₂ r E (F j c) x) ^ (pc / (d : ℝ))) ^ (1 / pc) :=
        ENNReal.rpow_le_rpow (lintegral_mono hpt) (by positivity)
    _ = ENNReal.ofReal M * _ := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hpc0.le ENNReal.ofReal_ne_top),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, mul_one_div_cancel hpc0.ne', ENNReal.rpow_one]

/-- Pure algebraic backward induction unrolling the Bourgain–Demeter multiscale recurrence
`A k ≤ Cstep * r_k^{ε₁} * (δ / ρ_k)^{-γ/2} * A (k + 1)^{1/2} * X^{1/2}` from `k = s` to `0`. -/
private lemma multiscale_backward_ind {s : ℕ} {δ ε₁ γ Cstep Cbase : ℝ}
    (hδ0 : 0 < δ) (hCstep : 0 < Cstep) (hCbase : 0 < Cbase)
    (A : ℕ → ℝ≥0∞) (X : ℝ≥0∞)
    (hbase : A s ≤ ENNReal.ofReal Cbase * X)
    (hstep : ∀ k < s,
      A k ≤ ENNReal.ofReal (Cstep *
          ((δ ^ ((2 : ℝ) ^ k / (2 : ℝ) ^ s)) ^ (-(1 / 2 : ℝ))) ^ ε₁ *
          (δ / δ ^ ((2 : ℝ) ^ k / (2 : ℝ) ^ s)) ^ (-γ / 2)) *
        A (k + 1) ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ)) :
    ∀ t ≤ s,
      A (s - t) ≤
        ENNReal.ofReal (Cstep ^ (2 - 2 / (2 : ℝ) ^ t) *
          Cbase ^ (1 / (2 : ℝ) ^ t) *
          δ ^ (-((t : ℝ) * ε₁ / (2 : ℝ) ^ (t + 1) +
            (1 - ((t : ℝ) + 2) / (2 : ℝ) ^ (t + 1)) * γ))) * X := by
  intro t ht
  induction t with
  | zero =>
    have h0 : Cstep ^ (2 - 2 / (2 : ℝ) ^ 0) * Cbase ^ (1 / (2 : ℝ) ^ 0) *
        δ ^ (-(((0 : ℕ) : ℝ) * ε₁ / (2 : ℝ) ^ (0 + 1) +
          (1 - (((0 : ℕ) : ℝ) + 2) / (2 : ℝ) ^ (0 + 1)) * γ)) = Cbase := by
      have h1 : (2 : ℝ) - 2 / (2 : ℝ) ^ 0 = 0 := by norm_num
      have h2 : (1 : ℝ) / (2 : ℝ) ^ 0 = 1 := by norm_num
      have h3 : -(((0 : ℕ) : ℝ) * ε₁ / (2 : ℝ) ^ (0 + 1) +
          (1 - (((0 : ℕ) : ℝ) + 2) / (2 : ℝ) ^ (0 + 1)) * γ) = 0 := by norm_num
      rw [h1, h2, h3, Real.rpow_zero, Real.rpow_one, Real.rpow_zero, one_mul, mul_one]
    rw [Nat.sub_zero, h0]
    exact hbase
  | succ n ih =>
    have hn_le : n ≤ s := by omega
    have hk_lt : s - (n + 1) < s := by omega
    have hk_succ : s - (n + 1) + 1 = s - n := by omega
    set k : ℕ := s - (n + 1)
    have hst := hstep k hk_lt
    rw [hk_succ] at hst
    have hih := ih hn_le
    have h2ks : (2 : ℝ) ^ k / (2 : ℝ) ^ s = 1 / (2 : ℝ) ^ (n + 1) := by
      rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
      congr 1; omega
    have hpow_rk : ((δ ^ ((2 : ℝ) ^ k / (2 : ℝ) ^ s)) ^ (-(1 / 2 : ℝ))) ^ ε₁ =
        δ ^ (-(ε₁ / (2 : ℝ) ^ (n + 2))) := by
      rw [h2ks, ← Real.rpow_mul hδ0.le, ← Real.rpow_mul hδ0.le]
      congr 1; rw [pow_succ]; ring
    have hpow_dr : (δ / δ ^ ((2 : ℝ) ^ k / (2 : ℝ) ^ s)) ^ (-γ / 2) =
        δ ^ (-(γ / 2 * (1 - 1 / (2 : ℝ) ^ (n + 1)))) := by
      rw [h2ks, show δ / δ ^ (1 / (2 : ℝ) ^ (n + 1)) = δ ^ (1 - 1 / (2 : ℝ) ^ (n + 1)) by
            rw [Real.rpow_sub hδ0, Real.rpow_one],
        ← Real.rpow_mul hδ0.le]
      congr 1; ring
    set En : ℝ := (n : ℝ) * ε₁ / (2 : ℝ) ^ (n + 1) +
      (1 - ((n : ℝ) + 2) / (2 : ℝ) ^ (n + 1)) * γ
    set En1 : ℝ := ((n + 1 : ℕ) : ℝ) * ε₁ / (2 : ℝ) ^ (n + 2) +
      (1 - (((n + 1 : ℕ) : ℝ) + 2) / (2 : ℝ) ^ (n + 2)) * γ
    have hcoeff_eq :
        Cstep * ((δ ^ ((2 : ℝ) ^ k / (2 : ℝ) ^ s)) ^ (-(1 / 2 : ℝ))) ^ ε₁ *
          (δ / δ ^ ((2 : ℝ) ^ k / (2 : ℝ) ^ s)) ^ (-γ / 2) *
          (Cstep ^ (2 - 2 / (2 : ℝ) ^ n) * Cbase ^ (1 / (2 : ℝ) ^ n) * δ ^ (-En)) ^
            (1 / 2 : ℝ) =
        Cstep ^ (2 - 2 / (2 : ℝ) ^ (n + 1)) * Cbase ^ (1 / (2 : ℝ) ^ (n + 1)) *
          δ ^ (-En1) := by
      rw [hpow_rk, hpow_dr,
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hCstep.le, ← Real.rpow_mul hCbase.le,
        ← Real.rpow_mul hδ0.le]
      have hCstep_exp :
          Cstep * Cstep ^ ((2 - 2 / (2 : ℝ) ^ n) * (1 / 2 : ℝ)) =
            Cstep ^ (2 - 2 / (2 : ℝ) ^ (n + 1)) := by
        conv_lhs => lhs; rw [← Real.rpow_one Cstep]
        rw [← Real.rpow_add hCstep]
        congr 1
        rw [pow_succ]
        field_simp [show (2 : ℝ) ^ n ≠ 0 by positivity]
        ring
      have hCbase_exp :
          Cbase ^ (1 / (2 : ℝ) ^ n * (1 / 2 : ℝ)) = Cbase ^ (1 / (2 : ℝ) ^ (n + 1)) := by
        congr 1
        rw [pow_succ]
        field_simp [show (2 : ℝ) ^ n ≠ 0 by positivity]
      have hδ_exp :
          δ ^ (-(ε₁ / (2 : ℝ) ^ (n + 2))) *
              δ ^ (-(γ / 2 * (1 - 1 / (2 : ℝ) ^ (n + 1)))) *
              δ ^ (-En * (1 / 2 : ℝ)) =
            δ ^ (-En1) := by
        rw [← Real.rpow_add hδ0, ← Real.rpow_add hδ0]
        congr 1
        dsimp only [En, En1]
        push_cast
        rw [show (2 : ℝ) ^ (n + 2) = 2 * (2 : ℝ) ^ (n + 1) by rw [pow_succ]; ring]
        field_simp [show (2 : ℝ) ^ (n + 1) ≠ 0 by positivity]
        ring
      calc Cstep * δ ^ (-(ε₁ / (2 : ℝ) ^ (n + 2))) *
              δ ^ (-(γ / 2 * (1 - 1 / (2 : ℝ) ^ (n + 1)))) *
              (Cstep ^ ((2 - 2 / (2 : ℝ) ^ n) * (1 / 2 : ℝ)) *
                Cbase ^ (1 / (2 : ℝ) ^ n * (1 / 2 : ℝ)) * δ ^ (-En * (1 / 2 : ℝ)))
          = (Cstep * Cstep ^ ((2 - 2 / (2 : ℝ) ^ n) * (1 / 2 : ℝ))) *
              Cbase ^ (1 / (2 : ℝ) ^ n * (1 / 2 : ℝ)) *
              (δ ^ (-(ε₁ / (2 : ℝ) ^ (n + 2))) *
                δ ^ (-(γ / 2 * (1 - 1 / (2 : ℝ) ^ (n + 1)))) *
                δ ^ (-En * (1 / 2 : ℝ))) := by ring
        _ = Cstep ^ (2 - 2 / (2 : ℝ) ^ (n + 1)) * Cbase ^ (1 / (2 : ℝ) ^ (n + 1)) *
              δ ^ (-En1) := by rw [hCstep_exp, hCbase_exp, hδ_exp]
    calc A k
        ≤ ENNReal.ofReal (Cstep *
              ((δ ^ ((2 : ℝ) ^ k / (2 : ℝ) ^ s)) ^ (-(1 / 2 : ℝ))) ^ ε₁ *
              (δ / δ ^ ((2 : ℝ) ^ k / (2 : ℝ) ^ s)) ^ (-γ / 2)) *
            A (s - n) ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) := hst
      _ ≤ ENNReal.ofReal (Cstep *
              ((δ ^ ((2 : ℝ) ^ k / (2 : ℝ) ^ s)) ^ (-(1 / 2 : ℝ))) ^ ε₁ *
              (δ / δ ^ ((2 : ℝ) ^ k / (2 : ℝ) ^ s)) ^ (-γ / 2)) *
            (ENNReal.ofReal (Cstep ^ (2 - 2 / (2 : ℝ) ^ n) *
              Cbase ^ (1 / (2 : ℝ) ^ n) * δ ^ (-En)) * X) ^ (1 / 2 : ℝ) *
            X ^ (1 / 2 : ℝ) := by gcongr
      _ = ENNReal.ofReal (Cstep *
              ((δ ^ ((2 : ℝ) ^ k / (2 : ℝ) ^ s)) ^ (-(1 / 2 : ℝ))) ^ ε₁ *
              (δ / δ ^ ((2 : ℝ) ^ k / (2 : ℝ) ^ s)) ^ (-γ / 2) *
            (Cstep ^ (2 - 2 / (2 : ℝ) ^ n) * Cbase ^ (1 / (2 : ℝ) ^ n) * δ ^ (-En)) ^
              (1 / 2 : ℝ)) * (X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            ENNReal.ofReal_mul (show 0 ≤ Cstep *
              ((δ ^ ((2 : ℝ) ^ k / (2 : ℝ) ^ s)) ^ (-(1 / 2 : ℝ))) ^ ε₁ *
              (δ / δ ^ ((2 : ℝ) ^ k / (2 : ℝ) ^ s)) ^ (-γ / 2) by positivity)]
          ring
      _ = ENNReal.ofReal (Cstep ^ (2 - 2 / (2 : ℝ) ^ (n + 1)) *
            Cbase ^ (1 / (2 : ℝ) ^ (n + 1)) * δ ^ (-En1)) * X := by
          rw [hcoeff_eq, ← ENNReal.rpow_add_of_nonneg (1 / 2) (1 / 2)
            (by norm_num) (by norm_num)]
          norm_num

/-- Trivial large-`δ` bound (`δMin < δ ≤ 1`) for the multilinear weighted-average norm. -/
private lemma multiscale_large_delta {d s : ℕ} (hd : 2 ≤ d)
    {rStar δMin δ γm : ℝ} (hrStar : 1 ≤ rStar) (hδMin : 0 < δMin) (hδ_gt : δMin < δ)
    (hδ1 : δ ≤ 1) (hγm_nn : 0 ≤ γm)
    (S : Fin d → Finset (EuclideanSpace ℝ (Fin (d - 1))))
    (hS : ∀ j, IsSeparatedBallCaps d δ (S j))
    (f : Fin d → EuclideanSpace ℝ (Fin (d - 1)) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (hf : ∀ j, ∀ c ∈ S j, tsupport ((𝓕 (f j c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
        EuclideanSpace ℝ (Fin d) → ℂ) ⊆ paraboloidBallCap d c δ) :
    (∫⁻ x : EuclideanSpace ℝ (Fin d),
      ∏ j : Fin d, weightedAvgLp (paraboloidCriticalReal d) rStar
        (multiscaleTopWeightExp d s) (fun y ↦ ∑ c ∈ S j, f j c y) x ^
          (paraboloidCriticalReal d / (d : ℝ))) ^ (1 / paraboloidCriticalReal d) ≤
      ENNReal.ofReal ((polyWeightMass d (multiscaleTopWeightExp d s)).toReal ^
          (1 / paraboloidCriticalReal d) *
        ((((d : ℝ) + 4) ^ (d - 1)) ^ (1 / 2 : ℝ)) *
        δMin ^ (-(((d - 1 : ℕ) : ℝ) / 4)) * δ ^ (-γm)) *
      ∏ j : Fin d, finsetL2Norm (S j)
        (fun c ↦ eLpNorm (f j c : EuclideanSpace ℝ (Fin d) → ℂ)
          (ENNReal.ofReal (paraboloidCriticalReal d)) volume) ^ (1 / (d : ℝ)) := by
  set pc : ℝ := paraboloidCriticalReal d
  set Etop : ℝ := multiscaleTopWeightExp d s
  have hd0 : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd0
  have hpc0 : 0 < pc := by linarith [paraboloidCriticalReal_gt_two hd]
  have hδ0 : 0 < δ := hδMin.trans hδ_gt
  have hEtop_gt : (d : ℝ) < Etop := multiscaleTopWeightExp_gt_d hd s
  have hMtop_fin : polyWeightMass d Etop ≠ (∞ : ℝ≥0∞) := polyWeightMass_ne_top hEtop_gt
  let Mtop : ℝ := (polyWeightMass d Etop).toReal
  have hMtop_pos : 0 < Mtop := ENNReal.toReal_pos (polyWeightMass_pos d Etop).ne' hMtop_fin
  have hMtop_eq : polyWeightMass d Etop = ENNReal.ofReal Mtop :=
    (ENNReal.ofReal_toReal hMtop_fin).symm
  let Ctriv : ℝ :=
    Mtop ^ (1 / pc) * ((((d : ℝ) + 4) ^ (d - 1)) ^ (1 / 2 : ℝ)) *
      δMin ^ (-(((d - 1 : ℕ) : ℝ) / 4))
  have hhold := lintegral_prod_le_prod_lintegral volume hd0
    (fun j x ↦ weightedAvgLp pc rStar Etop (fun y ↦ ∑ c ∈ S j, f j c y) x ^ (pc / (d : ℝ)))
    (fun j ↦ ((measurable_weightedAvgLp (zero_lt_one.trans_le hrStar)
      (Finset.measurable_sum (S j) fun c _ ↦ (f j c).continuous.measurable)).pow_const
        _).aemeasurable)
  have htriv_j : ∀ j,
      (∫⁻ x, weightedAvgLp pc rStar Etop (fun y ↦ ∑ c ∈ S j, f j c y) x ^ pc) ^ (1 / pc) ≤
        ENNReal.ofReal Ctriv *
          finsetL2Norm (S j) (fun c ↦ eLpNorm (f j c : EuclideanSpace ℝ (Fin d) → ℂ)
            (ENNReal.ofReal pc) volume) := by
    intro j
    have hmeas_sum : AEStronglyMeasurable (fun y ↦ ∑ c ∈ S j, f j c y) volume :=
      Finset.aestronglyMeasurable_fun_sum (S j) fun c _ ↦
        (f j c).continuous.aestronglyMeasurable
    rw [lintegral_weightedAvgLp_rpow_inv hpc0 (zero_lt_one.trans_le hrStar) hmeas_sum, hMtop_eq]
    have hdec_triv := hasBallCapDecoupling_trivial (d := d)
      (p := ENNReal.ofReal pc) (by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by linarith [paraboloidCriticalReal_gt_two hd]))
      hδ0 hδ1 (S j) (hS j) (f j) (hf j)
    calc ENNReal.ofReal Mtop ^ (1 / pc) *
            eLpNorm (fun y ↦ ∑ c ∈ S j, f j c y) (ENNReal.ofReal pc) volume
        ≤ ENNReal.ofReal Mtop ^ (1 / pc) *
            (ENNReal.ofReal ((((d : ℝ) + 4) ^ (d - 1)) * δ ^ (-((d - 1 : ℕ) : ℝ) / 2)) ^
              (1 / 2 : ℝ) *
              finsetL2Norm (S j) (fun c ↦ eLpNorm (f j c : EuclideanSpace ℝ (Fin d) → ℂ)
                (ENNReal.ofReal pc) volume)) := mul_le_mul_right hdec_triv _
      _ ≤ ENNReal.ofReal Ctriv *
            finsetL2Norm (S j) (fun c ↦ eLpNorm (f j c : EuclideanSpace ℝ (Fin d) → ℂ)
              (ENNReal.ofReal pc) volume) := by
          rw [← mul_assoc,
            ENNReal.ofReal_rpow_of_nonneg hMtop_pos.le (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          dsimp only [Ctriv]
          rw [Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul hδ0.le, ← mul_assoc]
          gcongr
          have hexp : -(((d - 1 : ℕ) : ℝ)) / 2 * (1 / 2 : ℝ) = -(((d - 1 : ℕ) : ℝ) / 4) := by
            ring
          rw [hexp]
          exact Real.rpow_le_rpow_of_nonpos hδMin hδ_gt.le (by rw [neg_nonpos]; positivity)
  have hδ_pow : (1 : ℝ) ≤ δ ^ (-γm) := by
    rw [Real.rpow_neg hδ0.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hδ0 _)).mpr (Real.rpow_le_one hδ0.le hδ1 hγm_nn)
  calc (∫⁻ x, ∏ j : Fin d, weightedAvgLp pc rStar Etop (fun y ↦ ∑ c ∈ S j, f j c y) x ^
          (pc / (d : ℝ))) ^ (1 / pc)
      ≤ (∏ j : Fin d, (∫⁻ x, (weightedAvgLp pc rStar Etop
            (fun y ↦ ∑ c ∈ S j, f j c y) x ^ (pc / (d : ℝ))) ^ (d : ℝ)) ^
              (1 / (d : ℝ))) ^ (1 / pc) := ENNReal.rpow_le_rpow hhold (by positivity)
    _ = ∏ j : Fin d, ((∫⁻ x, weightedAvgLp pc rStar Etop
          (fun y ↦ ∑ c ∈ S j, f j c y) x ^ pc) ^ (1 / pc)) ^ (1 / (d : ℝ)) := by
        rw [ennreal_finset_prod_rpow Finset.univ _ (by positivity)]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_comm (1 / (d : ℝ))]
        congr 1
        refine lintegral_congr fun x ↦ ?_
        rw [← ENNReal.rpow_mul, div_mul_cancel₀ pc hd_pos.ne']
    _ ≤ ∏ j : Fin d, (ENNReal.ofReal Ctriv *
          finsetL2Norm (S j) (fun c ↦ eLpNorm (f j c : EuclideanSpace ℝ (Fin d) → ℂ)
            (ENNReal.ofReal pc) volume)) ^ (1 / (d : ℝ)) :=
        Finset.prod_le_prod fun j _ ↦ ENNReal.rpow_le_rpow (htriv_j j) (by positivity)
    _ = ENNReal.ofReal Ctriv *
          ∏ j : Fin d, finsetL2Norm (S j) (fun c ↦ eLpNorm (f j c : EuclideanSpace ℝ (Fin d) → ℂ)
            (ENNReal.ofReal pc) volume) ^ (1 / (d : ℝ)) := by
        have hdn : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hdn]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, one_div_mul_cancel hd_pos.ne',
          ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal (Ctriv * δ ^ (-γm)) * _ := by
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        have hCtriv_nn : 0 ≤ Ctriv := by dsimp only [Ctriv]; positivity
        calc Ctriv = Ctriv * 1 := (mul_one Ctriv).symm
          _ ≤ Ctriv * δ ^ (-γm) := by gcongr

/-- Factor 1 in a single multiscale step: local $L^2$ orthogonality refines `T k` to `T (k + 1)`
at scale `r (k + 1)` with weight `E`. -/
private lemma multiscale_step_orthog {d : ℕ} (hd : 2 ≤ d)
    {r E Corth : ℝ} (_hCorth : 0 < Corth)
    (T₀ T₁ : Fin d → Finset (EuclideanSpace ℝ (Fin (d - 1))))
    (proj : Fin d → EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin (d - 1)))
    (hmaps : ∀ j, ∀ c₁ ∈ T₁ j, proj j c₁ ∈ T₀ j)
    (F₀ F₁ : Fin d → EuclideanSpace ℝ (Fin (d - 1)) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (hcell : ∀ j, ∀ c₀ ∈ T₀ j, ∀ x,
      weightedAvgLp 2 r E (F₀ j c₀) x ≤
        ENNReal.ofReal Corth *
          finsetL2Norm ((T₁ j).filter (fun c₁ ↦ proj j c₁ = c₀))
            (fun c₁ ↦ weightedAvgLp 2 r E (F₁ j c₁) x)) :
    multilinearAvgNorm 2 r E T₀ (fun j c ↦ (F₀ j c : EuclideanSpace ℝ (Fin d) → ℂ)) ≤
      ENNReal.ofReal Corth *
        multilinearAvgNorm 2 r E T₁ (fun j c ↦ (F₁ j c : EuclideanSpace ℝ (Fin d) → ℂ)) := by
  set pc : ℝ := paraboloidCriticalReal d
  have hd0 : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd0
  have hpc0 : 0 < pc := by linarith [paraboloidCriticalReal_gt_two hd]
  have hpt_j : ∀ j x,
      finsetL2Norm (T₀ j) (fun c ↦ weightedAvgLp 2 r E (F₀ j c) x) ≤
        ENNReal.ofReal Corth *
          finsetL2Norm (T₁ j) (fun c₁ ↦ weightedAvgLp 2 r E (F₁ j c₁) x) := by
    intro j x
    calc finsetL2Norm (T₀ j) (fun c₀ ↦ weightedAvgLp 2 r E (F₀ j c₀) x)
        ≤ finsetL2Norm (T₀ j)
            (fun c₀ ↦ ENNReal.ofReal Corth *
              finsetL2Norm ((T₁ j).filter (fun c₁ ↦ proj j c₁ = c₀))
                (fun c₁ ↦ weightedAvgLp 2 r E (F₁ j c₁) x)) :=
          finsetL2Norm_mono (fun c₀ hc₀ ↦ hcell j c₀ hc₀ x)
      _ = ENNReal.ofReal Corth *
            finsetL2Norm (T₀ j)
              (fun c₀ ↦ finsetL2Norm ((T₁ j).filter (fun c₁ ↦ proj j c₁ = c₀))
                (fun c₁ ↦ weightedAvgLp 2 r E (F₁ j c₁) x)) := finsetL2Norm_const_mul _ _ _
      _ = ENNReal.ofReal Corth *
            finsetL2Norm (T₁ j) (fun c₁ ↦ weightedAvgLp 2 r E (F₁ j c₁) x) := by
          congr 1
          simp only [finsetL2Norm_def]
          congr 1
          have hsq : ∀ c₀,
              ((∑ c₁ ∈ (T₁ j).filter (fun c₁ ↦ proj j c₁ = c₀),
                weightedAvgLp 2 r E (F₁ j c₁) x ^ 2) ^ (1 / 2 : ℝ)) ^ 2 =
              ∑ c₁ ∈ (T₁ j).filter (fun c₁ ↦ proj j c₁ = c₀),
                weightedAvgLp 2 r E (F₁ j c₁) x ^ 2 := fun c₀ ↦ by
            rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
          simp_rw [hsq]
          exact Finset.sum_fiberwise_of_maps_to (hmaps j) _
  simp only [multilinearAvgNorm_def]
  have hpt : ∀ x,
      ∏ j : Fin d, finsetL2Norm (T₀ j) (fun c ↦ weightedAvgLp 2 r E (F₀ j c) x) ^ (pc / (d : ℝ)) ≤
        ENNReal.ofReal Corth ^ pc *
          ∏ j : Fin d, finsetL2Norm (T₁ j)
            (fun c₁ ↦ weightedAvgLp 2 r E (F₁ j c₁) x) ^ (pc / (d : ℝ)) := fun x ↦ by
    calc ∏ j : Fin d, finsetL2Norm (T₀ j) (fun c ↦ weightedAvgLp 2 r E (F₀ j c) x) ^ (pc / (d : ℝ))
        ≤ ∏ j : Fin d, (ENNReal.ofReal Corth *
            finsetL2Norm (T₁ j) (fun c₁ ↦ weightedAvgLp 2 r E (F₁ j c₁) x)) ^ (pc / (d : ℝ)) :=
          Finset.prod_le_prod fun j _ ↦ ENNReal.rpow_le_rpow (hpt_j j x) (by positivity)
      _ = ENNReal.ofReal Corth ^ pc * _ := by
          have hpcd : 0 ≤ pc / (d : ℝ) := by positivity
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hpcd]
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, div_mul_cancel₀ pc hd_pos.ne']
  calc (∫⁻ x, ∏ j : Fin d, finsetL2Norm (T₀ j)
          (fun c ↦ weightedAvgLp 2 r E (F₀ j c) x) ^ (pc / (d : ℝ))) ^ (1 / pc)
      ≤ (∫⁻ x, ENNReal.ofReal Corth ^ pc *
          ∏ j : Fin d, finsetL2Norm (T₁ j)
            (fun c₁ ↦ weightedAvgLp 2 r E (F₁ j c₁) x) ^ (pc / (d : ℝ))) ^ (1 / pc) :=
        ENNReal.rpow_le_rpow (lintegral_mono hpt) (by positivity)
    _ = ENNReal.ofReal Corth * _ := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hpc0.le ENNReal.ofReal_ne_top),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, mul_one_div_cancel hpc0.ne', ENNReal.rpow_one]

/-- Factor 2 in a single multiscale step: decoupling rescaling from `ρ` down to `δ`
bounds `multilinearAvgNorm pc` of grouped dyadic packets by
`Mmax1^{1/pc} * Cdec * (δ/ρ)^{-γ} * X`. -/
private lemma multiscale_step_rescale {d : ℕ} (hd : 2 ≤ d)
    {δ ρ r E Mmax1 Cdec γ : ℝ} (hδ0 : 0 < δ) (hρ0 : 0 < ρ) (_hδρ : δ ≤ ρ)
    (hr : 0 < r) (hMmax1 : 0 < Mmax1) (_hCdec : 0 < Cdec)
    (hMass : polyWeightMass d E ^ (1 / paraboloidCriticalReal d) ≤
      ENNReal.ofReal (Mmax1 ^ (1 / paraboloidCriticalReal d)))
    (hdec : HasBallCapDecoupling d (ENNReal.ofReal (paraboloidCriticalReal d)) (δ / ρ)
      (ENNReal.ofReal (Cdec * (δ / ρ) ^ (-γ))))
    (S : Fin d → Finset (EuclideanSpace ℝ (Fin (d - 1))))
    (hS : ∀ j, IsSeparatedBallCaps d δ (S j))
    (f : Fin d → EuclideanSpace ℝ (Fin (d - 1)) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (hf : ∀ j, ∀ c ∈ S j, tsupport ((𝓕 (f j c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
        EuclideanSpace ℝ (Fin d) → ℂ) ⊆ paraboloidBallCap d c δ) :
    multilinearAvgNorm (paraboloidCriticalReal d) r E
        (fun j ↦ dyadicReps (S j) (dyadicLevel d ρ))
        (fun j c₀ ↦ ((∑ c ∈ (S j).filter (fun c ↦ dyadicProj (S j) (dyadicLevel d ρ) c = c₀),
          f j c : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ)) ≤
      ENNReal.ofReal (Mmax1 ^ (1 / paraboloidCriticalReal d) * Cdec * (δ / ρ) ^ (-γ)) *
        ∏ j : Fin d, finsetL2Norm (S j)
          (fun c ↦ eLpNorm (f j c : EuclideanSpace ℝ (Fin d) → ℂ)
            (ENNReal.ofReal (paraboloidCriticalReal d)) volume) ^ (1 / (d : ℝ)) := by
  classical
  set pc : ℝ := paraboloidCriticalReal d
  set m : ℕ := dyadicLevel d ρ
  have hd0 : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd0
  have hpc0 : 0 < pc := by linarith [paraboloidCriticalReal_gt_two hd]
  let F : Fin d → EuclideanSpace ℝ (Fin (d - 1)) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    fun j c₀ ↦ ∑ c ∈ (S j).filter (fun c ↦ dyadicProj (S j) m c = c₀), f j c
  have hpc_bd := multilinearAvgNorm_pc_le hd hr (E := E)
    (fun j ↦ dyadicReps (S j) m) (fun j c₀ ↦ (F j c₀ : EuclideanSpace ℝ (Fin d) → ℂ))
    (fun j c₀ _ ↦ (F j c₀).continuous.measurable)
  have hdec_k : HasBallCapDecoupling d (ENNReal.ofReal pc) (δ / (ρ ^ (1 / 2 : ℝ)) ^ 2)
      (ENNReal.ofReal (Cdec * (δ / ρ) ^ (-γ))) := by
    have hsq : (ρ ^ (1 / 2 : ℝ)) ^ 2 = ρ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]; norm_num
    rwa [hsq]
  have hresc_j : ∀ j,
      finsetL2Norm (dyadicReps (S j) m)
        (fun c₀ ↦ eLpNorm (F j c₀ : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal pc) volume) ≤
      ENNReal.ofReal (Cdec * (δ / ρ) ^ (-γ)) *
        finsetL2Norm (S j) (fun c ↦ eLpNorm (f j c : EuclideanSpace ℝ (Fin d) → ℂ)
          (ENNReal.ofReal pc) volume) := by
    intro j
    have hcell_dec : ∀ c₀ ∈ dyadicReps (S j) m,
        eLpNorm (F j c₀ : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal pc) volume ≤
          ENNReal.ofReal (Cdec * (δ / ρ) ^ (-γ)) *
            finsetL2Norm ((S j).filter (fun c ↦ dyadicProj (S j) m c = c₀))
              (fun c ↦ eLpNorm (f j c : EuclideanSpace ℝ (Fin d) → ℂ)
                (ENNReal.ofReal pc) volume) := by
      intro c₀ _hc₀
      have heval : (F j c₀ : EuclideanSpace ℝ (Fin d) → ℂ) =
          fun y ↦ ∑ c ∈ (S j).filter (fun c ↦ dyadicProj (S j) m c = c₀), f j c y := by
        ext y; dsimp only [F]; simp
      rw [heval]
      refine hasBallCapDecoupling_rescale hd0 hδ0 (Real.rpow_pos_of_pos hρ0 _)
        hdec_k c₀ _ ?_ ?_ (f j) (fun c hc ↦ hf j c (Finset.mem_filter.mp hc).1)
      · intro c hc
        have hfm := Finset.mem_filter.mp hc
        have hcell := dyadicCell_dyadicProj (m := m) hfm.1
        rw [hfm.2] at hcell
        have h1 := dyadicCell_dist_le hcell.symm
        have h2 := two_rpow_neg_dyadicLevel_le (by omega : 1 ≤ d) hρ0
        have hdm1 : ((d - 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ (d : ℝ) ^ (1 / 2 : ℝ) := by
          refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by norm_num)
          exact_mod_cast Nat.sub_le d 1
        calc ‖c - c₀‖
            ≤ ((d - 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) := h1
          _ ≤ (d : ℝ) ^ (1 / 2 : ℝ) *
                ((1 / (4 * (d : ℝ) ^ (1 / 2 : ℝ))) * ρ ^ (1 / 2 : ℝ)) :=
              mul_le_mul hdm1 h2 (by positivity) (by positivity)
          _ = (1 / 4 : ℝ) * ρ ^ (1 / 2 : ℝ) := by
              field_simp [show (d : ℝ) ^ (1 / 2 : ℝ) ≠ 0 by positivity]
          _ ≤ ρ ^ (1 / 2 : ℝ) := by nlinarith [Real.rpow_pos_of_pos hρ0 (1 / 2)]
      · intro c₁ hc₁ c₂ hc₂ hne
        exact (hS j).2 c₁ (Finset.mem_filter.mp hc₁).1 c₂ (Finset.mem_filter.mp hc₂).1 hne
    have hmaps : ∀ c ∈ S j, dyadicProj (S j) m c ∈ dyadicReps (S j) m := fun c hc ↦
      dyadicProj_mem_dyadicReps hc
    calc finsetL2Norm (dyadicReps (S j) m)
            (fun c₀ ↦ eLpNorm (F j c₀ : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal pc) volume)
        ≤ finsetL2Norm (dyadicReps (S j) m)
            (fun c₀ ↦ ENNReal.ofReal (Cdec * (δ / ρ) ^ (-γ)) *
              finsetL2Norm ((S j).filter (fun c ↦ dyadicProj (S j) m c = c₀))
                (fun c ↦ eLpNorm (f j c : EuclideanSpace ℝ (Fin d) → ℂ)
                  (ENNReal.ofReal pc) volume)) := finsetL2Norm_mono hcell_dec
      _ = ENNReal.ofReal (Cdec * (δ / ρ) ^ (-γ)) *
            finsetL2Norm (dyadicReps (S j) m) (fun c₀ ↦
              finsetL2Norm ((S j).filter (fun c ↦ dyadicProj (S j) m c = c₀))
                (fun c ↦ eLpNorm (f j c : EuclideanSpace ℝ (Fin d) → ℂ)
                  (ENNReal.ofReal pc) volume)) := finsetL2Norm_const_mul _ _ _
      _ = ENNReal.ofReal (Cdec * (δ / ρ) ^ (-γ)) *
            finsetL2Norm (S j) (fun c ↦ eLpNorm (f j c : EuclideanSpace ℝ (Fin d) → ℂ)
              (ENNReal.ofReal pc) volume) := by
          congr 1
          simp only [finsetL2Norm_def]
          congr 1
          have hsq : ∀ c₀,
              ((∑ c ∈ (S j).filter (fun c ↦ dyadicProj (S j) m c = c₀),
                eLpNorm (f j c : EuclideanSpace ℝ (Fin d) → ℂ)
                  (ENNReal.ofReal pc) volume ^ 2) ^ (1 / 2 : ℝ)) ^ 2 =
              ∑ c ∈ (S j).filter (fun c ↦ dyadicProj (S j) m c = c₀),
                eLpNorm (f j c : EuclideanSpace ℝ (Fin d) → ℂ)
                  (ENNReal.ofReal pc) volume ^ 2 := fun c₀ ↦ by
            rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
          simp_rw [hsq]
          exact Finset.sum_fiberwise_of_maps_to hmaps _
  calc multilinearAvgNorm pc r E (fun j ↦ dyadicReps (S j) m)
          (fun j c₀ ↦ (F j c₀ : EuclideanSpace ℝ (Fin d) → ℂ))
      ≤ polyWeightMass d E ^ (1 / pc) *
          ∏ j : Fin d, finsetL2Norm (dyadicReps (S j) m)
            (fun c₀ ↦ eLpNorm (F j c₀ : EuclideanSpace ℝ (Fin d) → ℂ)
              (ENNReal.ofReal pc) volume) ^ (1 / (d : ℝ)) := hpc_bd
    _ ≤ ENNReal.ofReal (Mmax1 ^ (1 / pc)) *
          ∏ j : Fin d, (ENNReal.ofReal (Cdec * (δ / ρ) ^ (-γ)) *
            finsetL2Norm (S j) (fun c ↦ eLpNorm (f j c : EuclideanSpace ℝ (Fin d) → ℂ)
              (ENNReal.ofReal pc) volume)) ^ (1 / (d : ℝ)) := by
        refine mul_le_mul hMass (Finset.prod_le_prod fun j _ ↦
          ENNReal.rpow_le_rpow (hresc_j j) (by positivity)) bot_le bot_le
    _ = ENNReal.ofReal (Mmax1 ^ (1 / pc) * Cdec * (δ / ρ) ^ (-γ)) * _ := by
        have hdn : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hdn]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, one_div_mul_cancel hd_pos.ne',
          ENNReal.rpow_one, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; ring

/-- Top Bernstein + dyadic orthogonality step from scale `rStar` to `r₀ = ρ₀^{-1/2}`. -/
private lemma multiscale_top_step {d s : ℕ} (hd : 2 ≤ d)
    {δ ρ₀ rStar Cbern Cdyad0 : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hρ₀ : 0 < ρ₀) (hρ₀1 : ρ₀ ≤ 1)
    (hδρ₀ : δ ≤ ρ₀) (hsqrt₀ : δ ^ (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * ρ₀ ^ (1 / 2 : ℝ))
    (hrStar : 1 ≤ rStar) (hr0_le : rStar ≤ ρ₀ ^ (-(1 / 2 : ℝ)))
    (hCbern : 0 < Cbern) (_hCdyad0 : 0 < Cdyad0)
    (hbern : ∀ {r₁ r₂ : ℝ}, 1 ≤ r₁ → r₁ ≤ r₂ →
      ∀ g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
        tsupport ((𝓕 g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
          EuclideanSpace ℝ (Fin d) → ℂ) ⊆ Metric.closedBall 0 6 →
        ∀ x, weightedAvgLp (paraboloidCriticalReal d) r₁ (multiscaleTopWeightExp d s) g x ≤
          ENNReal.ofReal (Cbern * r₂ ^ ((d : ℝ) / 2)) *
            weightedAvgLp 2 r₂ (multiscaleWeightExp d s 0) g x)
    (hdyad0 : ∀ {ρ r : ℝ}, 0 < ρ → ρ ≤ 1 → ρ ^ (-(1 / 2 : ℝ)) ≤ r →
      ∀ (T : Finset (EuclideanSpace ℝ (Fin (d - 1)))),
        Set.InjOn (dyadicCell (dyadicLevel d ρ)) (T : Set (EuclideanSpace ℝ (Fin (d - 1)))) →
        ∀ (G : EuclideanSpace ℝ (Fin (d - 1)) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
          (∀ c ∈ T, tsupport ((𝓕 (G c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
              EuclideanSpace ℝ (Fin d) → ℂ) ⊆ paraboloidBallCap d c ρ) →
          ∀ x, weightedAvgLp 2 r (multiscaleWeightExp d s 0) (fun y ↦ ∑ c ∈ T, G c y) x ≤
            ENNReal.ofReal Cdyad0 *
              finsetL2Norm T
                (fun c ↦ weightedAvgLp 2 r (multiscaleWeightExp d s 0) (G c) x))
    (S : Fin d → Finset (EuclideanSpace ℝ (Fin (d - 1))))
    (hS : ∀ j, IsSeparatedBallCaps d δ (S j))
    (f : Fin d → EuclideanSpace ℝ (Fin (d - 1)) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (hf : ∀ j, ∀ c ∈ S j, tsupport ((𝓕 (f j c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
        EuclideanSpace ℝ (Fin d) → ℂ) ⊆ paraboloidBallCap d c δ) :
    (∫⁻ x : EuclideanSpace ℝ (Fin d),
      ∏ j : Fin d, weightedAvgLp (paraboloidCriticalReal d) rStar
        (multiscaleTopWeightExp d s) (fun y ↦ ∑ c ∈ S j, f j c y) x ^
          (paraboloidCriticalReal d / (d : ℝ))) ^ (1 / paraboloidCriticalReal d) ≤
      ENNReal.ofReal (Cbern * (ρ₀ ^ (-(1 / 2 : ℝ))) ^ ((d : ℝ) / 2) * Cdyad0) *
        multilinearAvgNorm 2 (ρ₀ ^ (-(1 / 2 : ℝ))) (multiscaleWeightExp d s 0)
          (fun j ↦ dyadicReps (S j) (dyadicLevel d ρ₀))
          (fun j c₀ ↦ ((∑ c ∈ (S j).filter
            (fun c ↦ dyadicProj (S j) (dyadicLevel d ρ₀) c = c₀),
              f j c : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ)) := by
  classical
  set pc : ℝ := paraboloidCriticalReal d
  set Etop : ℝ := multiscaleTopWeightExp d s
  set r₀ : ℝ := ρ₀ ^ (-(1 / 2 : ℝ))
  set m₀ : ℕ := dyadicLevel d ρ₀
  have hd0 : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd0
  have hpc0 : 0 < pc := by linarith [paraboloidCriticalReal_gt_two hd]
  let F₀ : Fin d → EuclideanSpace ℝ (Fin (d - 1)) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    fun j c₀ ↦ ∑ c ∈ (S j).filter (fun c ↦ dyadicProj (S j) m₀ c = c₀), f j c
  have htop_j : ∀ j x,
      weightedAvgLp pc rStar Etop (fun y ↦ ∑ c ∈ S j, f j c y) x ≤
        ENNReal.ofReal (Cbern * r₀ ^ ((d : ℝ) / 2) * Cdyad0) *
          finsetL2Norm (dyadicReps (S j) m₀)
            (fun c₀ ↦ weightedAvgLp 2 r₀ (multiscaleWeightExp d s 0) (F₀ j c₀) x) := by
    intro j x
    have hsum_fn : (fun y ↦ ∑ c ∈ S j, f j c y) =
        ((∑ c ∈ S j, f j c : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
          EuclideanSpace ℝ (Fin d) → ℂ) := by ext y; simp
    have hsupp6 := tsupport_fourier_sum_subset_closedBall_six hd hδ0 hδ1 (S j) (hS j).1
      (f j) (hf j)
    have hb := hbern hrStar hr0_le (∑ c ∈ S j, f j c) hsupp6 x
    have hgroup : ((∑ c ∈ S j, f j c : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
          EuclideanSpace ℝ (Fin d) → ℂ) =
        fun y ↦ ∑ c₀ ∈ dyadicReps (S j) m₀, F₀ j c₀ y := by
      ext y
      have hmaps : ∀ c ∈ S j, dyadicProj (S j) m₀ c ∈ dyadicReps (S j) m₀ := fun c hc ↦
        dyadicProj_mem_dyadicReps hc
      rw [show ((∑ c ∈ S j, f j c : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) y) =
          ∑ c ∈ S j, f j c y by simp]
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun c₀ _ ↦ ?_
      dsimp only [F₀]; simp
    have hF₀_supp : ∀ c₀ ∈ dyadicReps (S j) m₀,
        tsupport ((𝓕 (F₀ j c₀) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
          EuclideanSpace ℝ (Fin d) → ℂ) ⊆ paraboloidBallCap d c₀ ρ₀ := by
      intro c₀ _hc₀
      refine tsupport_fourier_cell_subset_cap hd hδ0 hδρ₀ hsqrt₀ c₀ _ (fun c hc ↦ ?_) (f j)
        (fun c hc ↦ hf j c (Finset.mem_filter.mp hc).1)
      have hfm := Finset.mem_filter.mp hc
      have hcell := dyadicCell_dyadicProj (m := m₀) hfm.1
      rw [hfm.2] at hcell; exact hcell.symm
    have hdy := hdyad0 hρ₀ hρ₀1 le_rfl (dyadicReps (S j) m₀)
      (dyadicCell_injOn_dyadicReps (S j) m₀) (F₀ j) hF₀_supp x
    calc weightedAvgLp pc rStar Etop (fun y ↦ ∑ c ∈ S j, f j c y) x
        = weightedAvgLp pc rStar Etop
            ((∑ c ∈ S j, f j c : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
              EuclideanSpace ℝ (Fin d) → ℂ) x := by rw [hsum_fn]
      _ ≤ ENNReal.ofReal (Cbern * r₀ ^ ((d : ℝ) / 2)) *
            weightedAvgLp 2 r₀ (multiscaleWeightExp d s 0)
              ((∑ c ∈ S j, f j c : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
                EuclideanSpace ℝ (Fin d) → ℂ) x := hb
      _ = ENNReal.ofReal (Cbern * r₀ ^ ((d : ℝ) / 2)) *
            weightedAvgLp 2 r₀ (multiscaleWeightExp d s 0)
              (fun y ↦ ∑ c₀ ∈ dyadicReps (S j) m₀, F₀ j c₀ y) x := by rw [hgroup]
      _ ≤ ENNReal.ofReal (Cbern * r₀ ^ ((d : ℝ) / 2)) *
            (ENNReal.ofReal Cdyad0 *
              finsetL2Norm (dyadicReps (S j) m₀)
                (fun c₀ ↦ weightedAvgLp 2 r₀ (multiscaleWeightExp d s 0) (F₀ j c₀) x)) :=
          mul_le_mul_right hdy _
      _ = ENNReal.ofReal (Cbern * r₀ ^ ((d : ℝ) / 2) * Cdyad0) * _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have hpt : ∀ x,
      ∏ j : Fin d, weightedAvgLp pc rStar Etop (fun y ↦ ∑ c ∈ S j, f j c y) x ^
          (pc / (d : ℝ)) ≤
        ENNReal.ofReal (Cbern * r₀ ^ ((d : ℝ) / 2) * Cdyad0) ^ pc *
          ∏ j : Fin d, finsetL2Norm (dyadicReps (S j) m₀)
            (fun c₀ ↦ weightedAvgLp 2 r₀ (multiscaleWeightExp d s 0) (F₀ j c₀) x) ^
              (pc / (d : ℝ)) := fun x ↦ by
    calc ∏ j : Fin d, weightedAvgLp pc rStar Etop (fun y ↦ ∑ c ∈ S j, f j c y) x ^
            (pc / (d : ℝ))
        ≤ ∏ j : Fin d, (ENNReal.ofReal (Cbern * r₀ ^ ((d : ℝ) / 2) * Cdyad0) *
            finsetL2Norm (dyadicReps (S j) m₀)
              (fun c₀ ↦ weightedAvgLp 2 r₀ (multiscaleWeightExp d s 0) (F₀ j c₀) x)) ^
                (pc / (d : ℝ)) :=
          Finset.prod_le_prod fun j _ ↦ ENNReal.rpow_le_rpow (htop_j j x) (by positivity)
      _ = ENNReal.ofReal (Cbern * r₀ ^ ((d : ℝ) / 2) * Cdyad0) ^ pc * _ := by
          have hpcd : 0 ≤ pc / (d : ℝ) := by positivity
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hpcd]
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, div_mul_cancel₀ pc hd_pos.ne']
  simp only [multilinearAvgNorm_def]
  calc (∫⁻ x, ∏ j : Fin d, weightedAvgLp pc rStar Etop (fun y ↦ ∑ c ∈ S j, f j c y) x ^
          (pc / (d : ℝ))) ^ (1 / pc)
      ≤ (∫⁻ x, ENNReal.ofReal (Cbern * r₀ ^ ((d : ℝ) / 2) * Cdyad0) ^ pc *
          ∏ j : Fin d, finsetL2Norm (dyadicReps (S j) m₀)
            (fun c₀ ↦ weightedAvgLp 2 r₀ (multiscaleWeightExp d s 0) (F₀ j c₀) x) ^
              (pc / (d : ℝ))) ^ (1 / pc) :=
        ENNReal.rpow_le_rpow (lintegral_mono hpt) (by positivity)
    _ = ENNReal.ofReal (Cbern * r₀ ^ ((d : ℝ) / 2) * Cdyad0) * _ := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hpc0.le
          ENNReal.ofReal_ne_top), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, mul_one_div_cancel hpc0.ne', ENNReal.rpow_one]

/-- Small-`δ` multiscale regime (`δ ≤ min (1/16) (rStar^{-2^{s+1}})`) parameterized by atomic
scale-independent constants to keep unification lightweight. -/
private lemma multiscale_small_delta {d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s)
    {ν ε₁ γ Cdec rStar δ Cbern Cdyad0 CorthMax CinfMax Mmax1 Cstep Cbase : ℝ}
    (_hν : 0 < ν) (_hε₁ : 0 < ε₁) (_hγ : 0 ≤ γ) (hCdec : 0 < Cdec) (hrStar : 1 ≤ rStar)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδ16 : δ ≤ 1 / 16)
    (hδ_rStar : δ ≤ rStar ^ (-((2 : ℝ) ^ (s + 1))))
    (hCbern : 0 < Cbern) (hCdyad0 : 0 < Cdyad0) (hCorth : 0 < CorthMax) (hCinf : 0 < CinfMax)
    (hMmax1_pos : 0 < Mmax1) (hCstep_ge1 : 1 ≤ Cstep) (hCbase_pos : 0 < Cbase)
    (hCbase_eq : Cbase = Mmax1 ^ (1 / 2 : ℝ))
    (hCstep_bound : Mmax1 ^ (1 / 2 - 1 / paraboloidInflationExp d) * CinfMax *
      CorthMax ^ (1 / 2 : ℝ) * (Mmax1 ^ (1 / paraboloidCriticalReal d) * Cdec) ^ (1 / 2 : ℝ) ≤
        Cstep)
    (hMass_le : ∀ k ≤ s, ∀ e : ℝ, 0 ≤ e →
      polyWeightMass d (multiscaleWeightExp d s k) ^ e ≤ ENNReal.ofReal (Mmax1 ^ e))
    (hbern : ∀ {r₁ r₂ : ℝ}, 1 ≤ r₁ → r₁ ≤ r₂ →
      ∀ g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
        tsupport ((𝓕 g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
          EuclideanSpace ℝ (Fin d) → ℂ) ⊆ Metric.closedBall 0 6 →
        ∀ x, weightedAvgLp (paraboloidCriticalReal d) r₁ (multiscaleTopWeightExp d s) g x ≤
          ENNReal.ofReal (Cbern * r₂ ^ ((d : ℝ) / 2)) *
            weightedAvgLp 2 r₂ (multiscaleWeightExp d s 0) g x)
    (hdyad0 : ∀ {ρ r : ℝ}, 0 < ρ → ρ ≤ 1 → ρ ^ (-(1 / 2 : ℝ)) ≤ r →
      ∀ (T : Finset (EuclideanSpace ℝ (Fin (d - 1)))),
        Set.InjOn (dyadicCell (dyadicLevel d ρ)) (T : Set (EuclideanSpace ℝ (Fin (d - 1)))) →
        ∀ (G : EuclideanSpace ℝ (Fin (d - 1)) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
          (∀ c ∈ T, tsupport ((𝓕 (G c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
              EuclideanSpace ℝ (Fin d) → ℂ) ⊆ paraboloidBallCap d c ρ) →
          ∀ x, weightedAvgLp 2 r (multiscaleWeightExp d s 0) (fun y ↦ ∑ c ∈ T, G c y) x ≤
            ENNReal.ofReal Cdyad0 *
              finsetL2Norm T
                (fun c ↦ weightedAvgLp 2 r (multiscaleWeightExp d s 0) (G c) x))
    (hdyad_all : ∀ k : Fin s, ∀ {ρ r : ℝ}, 0 < ρ → ρ ≤ 1 → ρ ^ (-(1 / 2 : ℝ)) ≤ r →
      ∀ (T : Finset (EuclideanSpace ℝ (Fin (d - 1)))),
        Set.InjOn (dyadicCell (dyadicLevel d ρ)) (T : Set (EuclideanSpace ℝ (Fin (d - 1)))) →
        ∀ (G : EuclideanSpace ℝ (Fin (d - 1)) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
          (∀ c ∈ T, tsupport ((𝓕 (G c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
              EuclideanSpace ℝ (Fin d) → ℂ) ⊆ paraboloidBallCap d c ρ) →
          ∀ x, weightedAvgLp 2 r (multiscaleWeightExp d s k.val) (fun y ↦ ∑ c ∈ T, G c y) x ≤
            ENNReal.ofReal CorthMax *
              finsetL2Norm T
                (fun c ↦ weightedAvgLp 2 r (multiscaleWeightExp d s k.val) (G c) x))
    (horthS : ∀ {ρ r : ℝ}, 0 < ρ → ρ ^ (-(1 / 2 : ℝ)) ≤ r →
      ∀ (T : Finset (EuclideanSpace ℝ (Fin (d - 1)))),
        (∀ c₁ ∈ T, ∀ c₂ ∈ T, c₁ ≠ c₂ → 4 * ρ ^ (1 / 2 : ℝ) ≤ ‖c₁ - c₂‖) →
        ∀ (G : EuclideanSpace ℝ (Fin (d - 1)) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
          (∀ c ∈ T, tsupport ((𝓕 (G c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
              EuclideanSpace ℝ (Fin d) → ℂ) ⊆ paraboloidBallCap d c ρ) →
          ∀ x, weightedAvgLp 2 r (multiscaleWeightExp d s s) (fun y ↦ ∑ c ∈ T, G c y) x ≤
            ENNReal.ofReal CorthMax *
              finsetL2Norm T
                (fun c ↦ weightedAvgLp 2 r (multiscaleWeightExp d s s) (G c) x))
    (hinf_all : ∀ k : Fin s, ∀ {r : ℝ}, 1 ≤ r →
      ∀ (T : Fin d → Finset (EuclideanSpace ℝ (Fin (d - 1)))),
        (∀ j, ∀ c ∈ T j, ‖c‖ ≤ 1) →
        (∀ j, ((T j).card : ℝ) ≤ (24 * (d : ℝ) ^ (1 / 2 : ℝ)) ^ (d - 1) * r ^ ((d : ℝ) - 1)) →
        (∀ g : Fin d → EuclideanSpace ℝ (Fin (d - 1)), (∀ j, g j ∈ T j) →
          ν ≤ |(dirMatrix (fun j ↦ paraboloidNormal (g j))).det|) →
        ∀ (F : Fin d → EuclideanSpace ℝ (Fin (d - 1)) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
          (∀ j, ∀ c ∈ T j,
            tsupport ((𝓕 (F j c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
                EuclideanSpace ℝ (Fin d) → ℂ) ⊆ paraboloidBallCap d c (r ^ (-(2 : ℝ)))) →
          multilinearAvgNorm (paraboloidInflationExp d) r
              (multiscaleWeightExp d s (k.val + 1) + 2 * (d : ℝ) + 2) T
              (fun j c ↦ (F j c : EuclideanSpace ℝ (Fin d) → ℂ)) ≤
            ENNReal.ofReal (CinfMax * r ^ ε₁) *
              multilinearAvgNorm (paraboloidInflationExp d) (r * r)
                (multiscaleWeightExp d s (k.val + 1)) T
                (fun j c ↦ (F j c : EuclideanSpace ℝ (Fin d) → ℂ)))
    (hdec : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      HasBallCapDecoupling d (ENNReal.ofReal (paraboloidCriticalReal d)) ρ
        (ENNReal.ofReal (Cdec * ρ ^ (-γ))))
    (S : Fin d → Finset (EuclideanSpace ℝ (Fin (d - 1))))
    (hS : ∀ j, IsSeparatedBallCaps d δ (S j))
    (hdet : ∀ g : Fin d → EuclideanSpace ℝ (Fin (d - 1)), (∀ j, g j ∈ S j) →
      ν ≤ |(dirMatrix (fun j ↦ paraboloidNormal (g j))).det|)
    (f : Fin d → EuclideanSpace ℝ (Fin (d - 1)) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (hf : ∀ j, ∀ c ∈ S j, tsupport ((𝓕 (f j c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
        EuclideanSpace ℝ (Fin d) → ℂ) ⊆ paraboloidBallCap d c δ) :
    (∫⁻ x : EuclideanSpace ℝ (Fin d),
      ∏ j : Fin d, weightedAvgLp (paraboloidCriticalReal d) rStar
        (multiscaleTopWeightExp d s) (fun y ↦ ∑ c ∈ S j, f j c y) x ^
          (paraboloidCriticalReal d / (d : ℝ))) ^ (1 / paraboloidCriticalReal d) ≤
      ENNReal.ofReal (Cbern * Cdyad0 * Cstep ^ 2 * Cbase ^ ((2 : ℝ) ^ (-(s : ℝ))) *
          δ ^ (-multiscaleExponent d s ε₁ γ)) *
        ∏ j : Fin d, finsetL2Norm (S j)
          (fun c ↦ eLpNorm (f j c : EuclideanSpace ℝ (Fin d) → ℂ)
            (ENNReal.ofReal (paraboloidCriticalReal d)) volume) ^ (1 / (d : ℝ)) := by
  classical
  set pc : ℝ := paraboloidCriticalReal d
  set q : ℝ := paraboloidInflationExp d
  set γm : ℝ := multiscaleExponent d s ε₁ γ
  have hd0 : 0 < d := by omega
  have hpc_ge2 : 2 ≤ pc := (paraboloidCriticalReal_gt_two hd).le
  have hpc0 : 0 < pc := by linarith
  have hq_ge2 : 2 ≤ q := (paraboloidInflationExp_gt_two hd).le
  have hCstep_pos : 0 < Cstep := by linarith
  set X : ℝ≥0∞ := ∏ j : Fin d, finsetL2Norm (S j)
    (fun c ↦ eLpNorm (f j c : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal pc) volume) ^
      (1 / (d : ℝ))
  let ρ : ℕ → ℝ := fun k ↦ δ ^ ((2 : ℝ) ^ k / (2 : ℝ) ^ s)
  let r : ℕ → ℝ := fun k ↦ (ρ k) ^ (-(1 / 2 : ℝ))
  have hρ_pos : ∀ k, 0 < ρ k := fun k ↦ Real.rpow_pos_of_pos hδ0 _
  have hρ_le1 : ∀ k, ρ k ≤ 1 := fun k ↦ Real.rpow_le_one hδ0.le hδ1 (by positivity)
  have hr_ge1 : ∀ k, 1 ≤ r k := fun k ↦ by
    dsimp only [r]
    rw [Real.rpow_neg (hρ_pos k).le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos (hρ_pos k) _)).mpr
      (Real.rpow_le_one (hρ_pos k).le (hρ_le1 k) (by norm_num))
  have hr_pos : ∀ k, 0 < r k := fun k ↦ zero_lt_one.trans_le (hr_ge1 k)
  have hρ_eq_r : ∀ k, ρ k = (r k) ^ (-(2 : ℝ)) := fun k ↦ by
    dsimp only [r]; rw [← Real.rpow_mul (hρ_pos k).le]; norm_num
  have hr_step : ∀ k, r (k + 1) = r k * r k := fun k ↦ by
    have hρ_step : ρ (k + 1) = ρ k * ρ k := by
      dsimp only [ρ]; rw [← Real.rpow_add hδ0]; congr 1; rw [pow_succ]; ring
    dsimp only [r]; rw [hρ_step, Real.mul_rpow (hρ_pos k).le (hρ_pos k).le]
  have hρ_s : ρ s = δ := by dsimp only [ρ]; rw [div_self (by positivity), Real.rpow_one]
  have hδ_le_ρ : ∀ k ≤ s, δ ≤ ρ k := fun k hk ↦ by
    dsimp only [ρ]
    have hexp : (2 : ℝ) ^ k / (2 : ℝ) ^ s ≤ 1 := by
      rw [div_le_one (by positivity)]; exact pow_le_pow_right₀ (by norm_num) hk
    calc δ = δ ^ (1 : ℝ) := (Real.rpow_one δ).symm
      _ ≤ δ ^ ((2 : ℝ) ^ k / (2 : ℝ) ^ s) := Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 hexp
  have hδ_sqrt_le_half : ∀ k < s, δ ^ (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * (ρ k) ^ (1 / 2 : ℝ) := by
    intro k hk
    dsimp only [ρ]
    rw [← Real.rpow_mul hδ0.le]
    have h14 : (2 : ℝ) ^ k / (2 : ℝ) ^ s * (1 / 2 : ℝ) ≤ 1 / 4 := by
      have hks : (2 : ℝ) ^ k * 2 ≤ (2 : ℝ) ^ s := by
        rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) hk
      have hdiv : (2 : ℝ) ^ k / (2 : ℝ) ^ s ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
      linarith
    have hpow14 : δ ^ (1 / 2 - (2 : ℝ) ^ k / (2 : ℝ) ^ s * (1 / 2 : ℝ)) ≤ 1 / 2 := by
      calc δ ^ (1 / 2 - (2 : ℝ) ^ k / (2 : ℝ) ^ s * (1 / 2 : ℝ))
          ≤ δ ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 (by linarith)
        _ ≤ (1 / 16 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hδ0.le hδ16 (by norm_num)
        _ = 1 / 2 := by
            rw [show (1 / 16 : ℝ) = (1 / 2 : ℝ) ^ (4 : ℝ) by norm_num,
              ← Real.rpow_mul (by norm_num)]; norm_num
    calc δ ^ (1 / 2 : ℝ)
        = δ ^ (1 / 2 - (2 : ℝ) ^ k / (2 : ℝ) ^ s * (1 / 2 : ℝ)) *
            δ ^ ((2 : ℝ) ^ k / (2 : ℝ) ^ s * (1 / 2 : ℝ)) := by
          rw [← Real.rpow_add hδ0]; congr 1; ring
      _ ≤ (1 / 2 : ℝ) * δ ^ ((2 : ℝ) ^ k / (2 : ℝ) ^ s * (1 / 2 : ℝ)) := by gcongr
  have hrStar_le_r0 : rStar ≤ r 0 := by
    dsimp only [r, ρ]
    rw [← Real.rpow_mul hδ0.le, pow_zero]
    have hr0_pos : 0 < rStar := zero_lt_one.trans_le hrStar
    have hexp : (1 : ℝ) / (2 : ℝ) ^ s * -(1 / 2 : ℝ) = -(((2 : ℝ) ^ (s + 1))⁻¹) := by
      rw [pow_succ]; field_simp [show (2 : ℝ) ^ s ≠ 0 by positivity]
    rw [hexp]
    calc rStar = (rStar ^ (-((2 : ℝ) ^ (s + 1)))) ^ (-(((2 : ℝ) ^ (s + 1))⁻¹)) := by
          rw [← Real.rpow_mul hr0_pos.le, neg_mul_neg,
            mul_inv_cancel₀ (by positivity), Real.rpow_one]
      _ ≤ δ ^ (-(((2 : ℝ) ^ (s + 1))⁻¹)) :=
          Real.rpow_le_rpow_of_nonpos hδ0 hδ_rStar (by rw [neg_nonpos]; positivity)
  let m : ℕ → ℕ := fun k ↦ dyadicLevel d (ρ k)
  let T : ℕ → Fin d → Finset (EuclideanSpace ℝ (Fin (d - 1))) := fun k j ↦
    if k < s then dyadicReps (S j) (m k) else S j
  let F : ℕ → Fin d → EuclideanSpace ℝ (Fin (d - 1)) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    fun k j c₀ ↦
      if k < s then
        ∑ c ∈ (S j).filter (fun c ↦ dyadicProj (S j) (m k) c = c₀), f j c
      else f j c₀
  have hm_mono : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → m k₁ ≤ m k₂ := fun {k₁ k₂} h12 ↦ by
    refine dyadicLevel_mono (hρ_pos k₂) ?_
    dsimp only [ρ]
    exact Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1
      (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h12) (by positivity))
  have hT_sub : ∀ k j, T k j ⊆ S j := fun k j ↦ by
    dsimp only [T]; split_ifs
    · exact dyadicReps_subset (S j) (m k)
    · exact Finset.Subset.rfl
  have hT_card : ∀ k < s, ∀ j,
      ((T k j).card : ℝ) ≤ (24 * (d : ℝ) ^ (1 / 2 : ℝ)) ^ (d - 1) * (r k) ^ ((d : ℝ) - 1) := by
    intro k hk j
    dsimp only [T]; rw [ite_eq_left hk]
    have h1 := card_dyadicReps_le (S j) (m k) (hS j).1
    have h2m_lt : (2 : ℝ) ^ (m k) ≤ 8 * (d : ℝ) ^ (1 / 2 : ℝ) * r k := by
      have hlt := lt_two_rpow_neg_dyadicLevel (by omega : 1 ≤ d) (hρ_pos k) (hρ_le1 k)
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div, ← div_eq_inv_mul,
        inv_eq_one_div, div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at hlt
      dsimp only [r]
      rw [Real.rpow_neg (hρ_pos k).le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      linarith
    calc ((dyadicReps (S j) (m k)).card : ℝ)
        ≤ (3 : ℝ) ^ (d - 1) * ((2 : ℝ) ^ (m k)) ^ (d - 1) := h1
      _ ≤ (3 : ℝ) ^ (d - 1) * (8 * (d : ℝ) ^ (1 / 2 : ℝ) * r k) ^ (d - 1) := by gcongr
      _ = (24 * (d : ℝ) ^ (1 / 2 : ℝ)) ^ (d - 1) * (r k) ^ (d - 1) := by
          rw [mul_pow, ← mul_assoc, ← mul_pow]; ring
      _ = (24 * (d : ℝ) ^ (1 / 2 : ℝ)) ^ (d - 1) * (r k) ^ ((d : ℝ) - 1) := by
          rw [← Real.rpow_natCast (r k), Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hF_supp : ∀ k < s, ∀ j, ∀ c₀ ∈ T k j,
      tsupport ((𝓕 (F k j c₀) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
        EuclideanSpace ℝ (Fin d) → ℂ) ⊆ paraboloidBallCap d c₀ (ρ k) := by
    intro k hk j c₀ hc₀
    dsimp only [F]; rw [ite_eq_left hk]
    dsimp only [T] at hc₀; rw [ite_eq_left hk] at hc₀
    refine tsupport_fourier_cell_subset_cap hd hδ0 (hδ_le_ρ k hk.le)
      (hδ_sqrt_le_half k hk) c₀ _ (fun c hc ↦ ?_) (f j)
      (fun c hc ↦ hf j c (Finset.mem_filter.mp hc).1)
    have hfm := Finset.mem_filter.mp hc
    have hcell := dyadicCell_dyadicProj (m := m k) hfm.1
    rw [hfm.2] at hcell; exact hcell.symm
  have hF_nest : ∀ k < s, ∀ j, ∀ c₀ ∈ T k j, ∀ y : EuclideanSpace ℝ (Fin d),
      F k j c₀ y =
        ∑ c₁ ∈ (T (k + 1) j).filter (fun c₁ ↦ dyadicProj (S j) (m k) c₁ = c₀),
          F (k + 1) j c₁ y := by
    intro k hk j c₀ _hc₀ y
    dsimp only [F]; rw [ite_eq_left hk]
    rw [show ((∑ c ∈ (S j).filter (fun c ↦ dyadicProj (S j) (m k) c = c₀),
        f j c : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) y) =
        ∑ c ∈ (S j).filter (fun c ↦ dyadicProj (S j) (m k) c = c₀), f j c y by simp]
    by_cases hk1 : k + 1 < s
    · simp only [T, ite_eq_left hk1]
      have hmaps : ∀ c ∈ (S j).filter (fun c ↦ dyadicProj (S j) (m k) c = c₀),
          dyadicProj (S j) (m (k + 1)) c ∈
            (dyadicReps (S j) (m (k + 1))).filter
              (fun c₁ ↦ dyadicProj (S j) (m k) c₁ = c₀) := by
        intro c hc
        have hfm := Finset.mem_filter.mp hc
        rw [Finset.mem_filter]
        refine ⟨dyadicProj_mem_dyadicReps hfm.1, ?_⟩
        rw [dyadicProj_dyadicProj (hm_mono (Nat.le_succ k)) hfm.1, hfm.2]
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun c₁ hc₁ ↦ ?_
      have hc₁_fm := Finset.mem_filter.mp hc₁
      rw [show ((∑ c ∈ (S j).filter (fun c ↦ dyadicProj (S j) (m (k + 1)) c = c₁),
          f j c : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) y) =
          ∑ c ∈ (S j).filter (fun c ↦ dyadicProj (S j) (m (k + 1)) c = c₁), f j c y by simp]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext c; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hcS, _⟩, hproj⟩; exact ⟨hcS, hproj⟩
      · rintro ⟨hcS, hproj⟩
        refine ⟨⟨hcS, ?_⟩, hproj⟩
        rw [← dyadicProj_dyadicProj (hm_mono (Nat.le_succ k)) hcS, hproj, hc₁_fm.2]
    · simp only [T, ite_eq_right hk1]
  let A : ℕ → ℝ≥0∞ := fun k ↦
    multilinearAvgNorm 2 (r k) (multiscaleWeightExp d s k) (T k)
      (fun j c ↦ (F k j c : EuclideanSpace ℝ (Fin d) → ℂ))
  have hbase : A s ≤ ENNReal.ofReal Cbase * X := by
    have hexp : 0 ≤ 1 / 2 - 1 / pc := by
      rw [sub_nonneg, one_div_le_one_div hpc0 zero_lt_two]; exact hpc_ge2
    have h1 := multilinearAvgNorm_le_of_le hd zero_lt_two hpc_ge2 (hr_pos s)
      (hMass_le s le_rfl _ hexp) (T s) (F s)
    have h2 : multilinearAvgNorm pc (r s) (multiscaleWeightExp d s s) (T s)
          (fun j c ↦ (F s j c : EuclideanSpace ℝ (Fin d) → ℂ)) ≤
        polyWeightMass d (multiscaleWeightExp d s s) ^ (1 / pc) * X := by
      have hTs_eq : T s = S := by ext j c; simp [T]
      have hFs_eq : (fun j c ↦ (F s j c : EuclideanSpace ℝ (Fin d) → ℂ)) =
          fun j c ↦ (f j c : EuclideanSpace ℝ (Fin d) → ℂ) := by
        ext j c y; simp [F]
      rw [hTs_eq, hFs_eq]
      exact multilinearAvgNorm_pc_le hd (hr_pos s) (E := multiscaleWeightExp d s s)
        S (fun j c ↦ (f j c : EuclideanSpace ℝ (Fin d) → ℂ))
        (fun j c _ ↦ (f j c).continuous.measurable)
    calc A s ≤ ENNReal.ofReal (Mmax1 ^ (1 / 2 - 1 / pc)) *
            (polyWeightMass d (multiscaleWeightExp d s s) ^ (1 / pc) * X) :=
          h1.trans (mul_le_mul_right h2 _)
      _ ≤ ENNReal.ofReal (Mmax1 ^ (1 / 2 - 1 / pc)) *
            (ENNReal.ofReal (Mmax1 ^ (1 / pc)) * X) :=
          mul_le_mul_right (mul_le_mul_left (hMass_le s le_rfl _ (by positivity)) _) _
      _ = ENNReal.ofReal Cbase * X := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hMmax1_pos]
          congr 2; rw [hCbase_eq]; congr 1; ring
  have hstep : ∀ k < s,
      A k ≤ ENNReal.ofReal (Cstep * (r k) ^ ε₁ * (δ / ρ k) ^ (-γ / 2)) *
        A (k + 1) ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) := by
    intro k hk
    have hexp2q : 0 ≤ 1 / 2 - 1 / q := by
      rw [sub_nonneg, one_div_le_one_div (by linarith) zero_lt_two]; exact hq_ge2
    have h2q := multilinearAvgNorm_le_of_le hd zero_lt_two hq_ge2 (hr_pos k)
      (hMass_le k hk.le _ hexp2q) (T k) (F k)
    have hbi : multilinearAvgNorm q (r k) (multiscaleWeightExp d s k) (T k)
          (fun j c ↦ (F k j c : EuclideanSpace ℝ (Fin d) → ℂ)) ≤
        ENNReal.ofReal (CinfMax * (r k) ^ ε₁) *
          multilinearAvgNorm q (r (k + 1)) (multiscaleWeightExp d s (k + 1)) (T k)
            (fun j c ↦ (F k j c : EuclideanSpace ℝ (Fin d) → ℂ)) := by
      rw [multiscaleWeightExp_step hk, hr_step k]
      exact hinf_all ⟨k, hk⟩ (hr_ge1 k) (T k)
        (fun j c hc ↦ (hS j).1 c (hT_sub k j hc)) (hT_card k hk)
        (fun g hg ↦ hdet g (fun j ↦ hT_sub k j (hg j))) (F k)
        (fun j c hc ↦ by rw [← hρ_eq_r k]; exact hF_supp k hk j c hc)
    have hinterp := multilinearAvgNorm_interp_le hd (hr_pos (k + 1))
      (E := multiscaleWeightExp d s (k + 1)) (T k)
      (fun j c ↦ (F k j c : EuclideanSpace ℝ (Fin d) → ℂ))
      (fun j c _ ↦ (F k j c).continuous.measurable)
    have hfac1 : multilinearAvgNorm 2 (r (k + 1)) (multiscaleWeightExp d s (k + 1)) (T k)
          (fun j c ↦ (F k j c : EuclideanSpace ℝ (Fin d) → ℂ)) ≤
        ENNReal.ofReal CorthMax * A (k + 1) := by
      refine multiscale_step_orthog hd hCorth (T k) (T (k + 1))
        (fun j c₁ ↦ dyadicProj (S j) (m k) c₁)
        (fun j c₁ hc₁ ↦ by
          dsimp only [T]; rw [ite_eq_left hk]
          exact dyadicProj_mem_dyadicReps (hT_sub (k + 1) j hc₁))
        (F k) (F (k + 1)) fun j c₀ hc₀ x ↦ ?_
      have heval : (F k j c₀ : EuclideanSpace ℝ (Fin d) → ℂ) =
          fun y ↦ ∑ c₁ ∈ (T (k + 1) j).filter (fun c₁ ↦ dyadicProj (S j) (m k) c₁ = c₀),
            F (k + 1) j c₁ y := funext (hF_nest k hk j c₀ hc₀)
      rw [heval]
      by_cases hk1 : k + 1 < s
      · have hinj_sub : Set.InjOn (dyadicCell (m (k + 1)))
            (((T (k + 1) j).filter (fun c₁ ↦ dyadicProj (S j) (m k) c₁ = c₀)) :
              Set (EuclideanSpace ℝ (Fin (d - 1)))) := by
          refine (dyadicCell_injOn_dyadicReps (S j) (m (k + 1))).mono ?_
          intro c₁ hc₁
          rw [Finset.mem_coe] at hc₁ ⊢
          have hmem := (Finset.mem_filter.mp hc₁).1
          dsimp only [T] at hmem; rw [ite_eq_left hk1] at hmem; exact hmem
        exact hdyad_all ⟨k + 1, hk1⟩ (hρ_pos (k + 1)) (hρ_le1 (k + 1)) le_rfl
          _ hinj_sub (F (k + 1) j)
          (fun c₁ hc₁ ↦ hF_supp (k + 1) hk1 j c₁ (Finset.mem_filter.mp hc₁).1) x
      · have hks : k + 1 = s := by omega
        rw [hks]
        have hsep_sub :
            ∀ c₁ ∈ (T s j).filter (fun c₁ ↦ dyadicProj (S j) (m k) c₁ = c₀),
            ∀ c₂ ∈ (T s j).filter (fun c₁ ↦ dyadicProj (S j) (m k) c₁ = c₀),
            c₁ ≠ c₂ → 4 * δ ^ (1 / 2 : ℝ) ≤ ‖c₁ - c₂‖ := fun c₁ hc₁ c₂ hc₂ hne ↦
          (hS j).2 c₁ (hT_sub s j (Finset.mem_filter.mp hc₁).1)
            c₂ (hT_sub s j (Finset.mem_filter.mp hc₂).1) hne
        exact horthS hδ0 (by rw [← hρ_s])
          ((T s j).filter (fun c₁ ↦ dyadicProj (S j) (m k) c₁ = c₀))
          hsep_sub (F s j)
          (fun c₁ hc₁ ↦ by
            dsimp only [F]; rw [ite_eq_right (lt_irrefl s)]
            exact hf j c₁ (hT_sub s j (Finset.mem_filter.mp hc₁).1)) x
    have hfac2 : multilinearAvgNorm pc (r (k + 1)) (multiscaleWeightExp d s (k + 1)) (T k)
          (fun j c ↦ (F k j c : EuclideanSpace ℝ (Fin d) → ℂ)) ≤
        ENNReal.ofReal (Mmax1 ^ (1 / pc) * Cdec * (δ / ρ k) ^ (-γ)) * X := by
      have hTk_eq : T k = fun j ↦ dyadicReps (S j) (m k) := by
        ext j c; dsimp only [T]; rw [ite_eq_left hk]
      have hFk_eq : ∀ j c₀, (F k j c₀ : EuclideanSpace ℝ (Fin d) → ℂ) =
          ((∑ c ∈ (S j).filter (fun c ↦ dyadicProj (S j) (m k) c = c₀),
            f j c : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) := by
        intro j c₀; dsimp only [F]; rw [ite_eq_left hk]
      rw [hTk_eq]; simp_rw [hFk_eq]
      exact multiscale_step_rescale hd hδ0 (hρ_pos k) (hδ_le_ρ k hk.le) (hr_pos (k + 1))
        hMmax1_pos hCdec (hMass_le (k + 1) (by omega) _ (by positivity))
        (hdec (δ / ρ k) (div_pos hδ0 (hρ_pos k)) ((div_le_one (hρ_pos k)).mpr (hδ_le_ρ k hk.le)))
        S hS f hf
    calc A k
        ≤ ENNReal.ofReal (Mmax1 ^ (1 / 2 - 1 / q)) *
            (ENNReal.ofReal (CinfMax * (r k) ^ ε₁) *
              ((ENNReal.ofReal CorthMax * A (k + 1)) ^ (1 / 2 : ℝ) *
                (ENNReal.ofReal (Mmax1 ^ (1 / pc) * Cdec * (δ / ρ k) ^ (-γ)) * X) ^
                  (1 / 2 : ℝ))) :=
          h2q.trans (mul_le_mul_right (hbi.trans (mul_le_mul_right
            (hinterp.trans (mul_le_mul (ENNReal.rpow_le_rpow hfac1 (by positivity))
              (ENNReal.rpow_le_rpow hfac2 (by positivity)) bot_le bot_le)) _)) _)
      _ ≤ ENNReal.ofReal (Cstep * (r k) ^ ε₁ * (δ / ρ k) ^ (-γ / 2)) *
            A (k + 1) ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.ofReal_rpow_of_nonneg hCorth.le (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
          have hprod : Mmax1 ^ (1 / 2 - 1 / q) * (CinfMax * (r k) ^ ε₁) *
              CorthMax ^ (1 / 2 : ℝ) *
                (Mmax1 ^ (1 / pc) * Cdec * (δ / ρ k) ^ (-γ)) ^ (1 / 2 : ℝ) =
              Mmax1 ^ (1 / 2 - 1 / q) * CinfMax * CorthMax ^ (1 / 2 : ℝ) *
                (Mmax1 ^ (1 / pc) * Cdec) ^ (1 / 2 : ℝ) *
                (r k) ^ ε₁ * (δ / ρ k) ^ (-γ / 2) := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul (div_pos hδ0 (hρ_pos k)).le,
              show -γ * (1 / 2 : ℝ) = -γ / 2 by ring]; ring
          have hrearr : ENNReal.ofReal (Mmax1 ^ (1 / 2 - 1 / q)) *
              (ENNReal.ofReal (CinfMax * (r k) ^ ε₁) *
                (ENNReal.ofReal (CorthMax ^ (1 / 2 : ℝ)) * A (k + 1) ^ (1 / 2 : ℝ) *
                  (ENNReal.ofReal ((Mmax1 ^ (1 / pc) * Cdec * (δ / ρ k) ^ (-γ)) ^ (1 / 2 : ℝ)) *
                    X ^ (1 / 2 : ℝ)))) =
              ENNReal.ofReal (Mmax1 ^ (1 / 2 - 1 / q) * CinfMax * CorthMax ^ (1 / 2 : ℝ) *
                  (Mmax1 ^ (1 / pc) * Cdec) ^ (1 / 2 : ℝ) *
                  (r k) ^ ε₁ * (δ / ρ k) ^ (-γ / 2)) *
                A (k + 1) ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) := by
            calc ENNReal.ofReal (Mmax1 ^ (1 / 2 - 1 / q)) *
                  (ENNReal.ofReal (CinfMax * (r k) ^ ε₁) *
                    (ENNReal.ofReal (CorthMax ^ (1 / 2 : ℝ)) * A (k + 1) ^ (1 / 2 : ℝ) *
                      (ENNReal.ofReal
                          ((Mmax1 ^ (1 / pc) * Cdec * (δ / ρ k) ^ (-γ)) ^ (1 / 2 : ℝ)) *
                        X ^ (1 / 2 : ℝ))))
                = (ENNReal.ofReal (Mmax1 ^ (1 / 2 - 1 / q)) *
                    ENNReal.ofReal (CinfMax * (r k) ^ ε₁) *
                    ENNReal.ofReal (CorthMax ^ (1 / 2 : ℝ)) *
                    ENNReal.ofReal
                      ((Mmax1 ^ (1 / pc) * Cdec * (δ / ρ k) ^ (-γ)) ^ (1 / 2 : ℝ))) *
                    A (k + 1) ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) := by ring
              _ = ENNReal.ofReal (Mmax1 ^ (1 / 2 - 1 / q) * CinfMax * CorthMax ^ (1 / 2 : ℝ) *
                    (Mmax1 ^ (1 / pc) * Cdec) ^ (1 / 2 : ℝ) *
                    (r k) ^ ε₁ * (δ / ρ k) ^ (-γ / 2)) *
                  A (k + 1) ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) := by
                  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
                    ← ENNReal.ofReal_mul (by positivity), hprod]
          rw [hrearr]
          refine mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) _
          have hrk_nn : 0 ≤ (r k) ^ ε₁ := by positivity
          have hdr_nn : 0 ≤ (δ / ρ k) ^ (-γ / 2) := by positivity
          have hle1 : Mmax1 ^ (1 / 2 - 1 / q) * CinfMax * CorthMax ^ (1 / 2 : ℝ) *
              (Mmax1 ^ (1 / pc) * Cdec) ^ (1 / 2 : ℝ) * (r k) ^ ε₁ ≤ Cstep * (r k) ^ ε₁ :=
            mul_le_mul_of_nonneg_right hCstep_bound hrk_nn
          exact mul_le_mul_of_nonneg_right hle1 hdr_nn
  have hA0 := multiscale_backward_ind hδ0 hCstep_pos hCbase_pos A X hbase hstep s le_rfl
  rw [Nat.sub_self] at hA0
  have htop_all :
      (∫⁻ x : EuclideanSpace ℝ (Fin d),
        ∏ j : Fin d, weightedAvgLp pc rStar (multiscaleTopWeightExp d s)
          (fun y ↦ ∑ c ∈ S j, f j c y) x ^ (pc / (d : ℝ))) ^ (1 / pc) ≤
        ENNReal.ofReal (Cbern * (r 0) ^ ((d : ℝ) / 2) * Cdyad0) * A 0 := by
    have h0 := multiscale_top_step (s := s) hd hδ0 hδ1 (hρ_pos 0) (hρ_le1 0)
      (hδ_le_ρ 0 (Nat.zero_le s)) (hδ_sqrt_le_half 0 hs) hrStar hrStar_le_r0
      hCbern hCdyad0 hbern hdyad0 S hS f hf
    have hT0 : (fun j ↦ dyadicReps (S j) (dyadicLevel d (ρ 0))) = T 0 := by
      ext j c; dsimp only [T, m]; rw [ite_eq_left (by omega : 0 < s)]
    have hF0 : (fun j c₀ ↦ ((∑ c ∈ (S j).filter
          (fun c ↦ dyadicProj (S j) (dyadicLevel d (ρ 0)) c = c₀),
            f j c : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ)) =
        fun j c₀ ↦ (F 0 j c₀ : EuclideanSpace ℝ (Fin d) → ℂ) := by
      ext j c₀ y; dsimp only [F, m]; rw [ite_eq_left (by omega : 0 < s)]
    simpa only [A, r, hT0, hF0] using h0
  have hr0_pow : (r 0) ^ ((d : ℝ) / 2) = δ ^ (-((d : ℝ) / (2 : ℝ) ^ (s + 2))) := by
    dsimp only [r, ρ]
    rw [pow_zero, ← Real.rpow_mul hδ0.le, ← Real.rpow_mul hδ0.le]
    congr 1
    rw [show (2 : ℝ) ^ (s + 2) = 4 * (2 : ℝ) ^ s by rw [pow_succ, pow_succ]; ring]
    field_simp [show (2 : ℝ) ^ s ≠ 0 by positivity]; ring
  have hCstep_bd : Cstep ^ (2 - 2 / (2 : ℝ) ^ s) ≤ Cstep ^ 2 := by
    rw [← Real.rpow_natCast Cstep 2]
    refine Real.rpow_le_rpow_of_exponent_le hCstep_ge1 ?_
    have hpos : (0 : ℝ) ≤ 2 / (2 : ℝ) ^ s := by positivity
    push_cast; linarith
  have hCbase_rpow : Cbase ^ (1 / (2 : ℝ) ^ s) = Cbase ^ ((2 : ℝ) ^ (-(s : ℝ))) := by
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div]
  have hfinal_const :
      Cbern * (r 0) ^ ((d : ℝ) / 2) * Cdyad0 *
        (Cstep ^ (2 - 2 / (2 : ℝ) ^ s) * Cbase ^ (1 / (2 : ℝ) ^ s) *
          δ ^ (-((s : ℝ) * ε₁ / (2 : ℝ) ^ (s + 1) +
            (1 - ((s : ℝ) + 2) / (2 : ℝ) ^ (s + 1)) * γ))) ≤
        Cbern * Cdyad0 * Cstep ^ 2 * Cbase ^ ((2 : ℝ) ^ (-(s : ℝ))) * δ ^ (-γm) := by
    rw [hr0_pow, hCbase_rpow]
    have hδ_comb :
        δ ^ (-((d : ℝ) / (2 : ℝ) ^ (s + 2))) *
            δ ^ (-((s : ℝ) * ε₁ / (2 : ℝ) ^ (s + 1) +
              (1 - ((s : ℝ) + 2) / (2 : ℝ) ^ (s + 1)) * γ)) =
          δ ^ (-γm) := by
      rw [← Real.rpow_add hδ0]; congr 1; dsimp only [γm, multiscaleExponent]; ring
    calc Cbern * δ ^ (-((d : ℝ) / (2 : ℝ) ^ (s + 2))) * Cdyad0 *
            (Cstep ^ (2 - 2 / (2 : ℝ) ^ s) * Cbase ^ ((2 : ℝ) ^ (-(s : ℝ))) *
              δ ^ (-((s : ℝ) * ε₁ / (2 : ℝ) ^ (s + 1) +
                (1 - ((s : ℝ) + 2) / (2 : ℝ) ^ (s + 1)) * γ)))
        = (Cbern * Cdyad0 * Cstep ^ (2 - 2 / (2 : ℝ) ^ s) *
            Cbase ^ ((2 : ℝ) ^ (-(s : ℝ)))) *
            (δ ^ (-((d : ℝ) / (2 : ℝ) ^ (s + 2))) *
              δ ^ (-((s : ℝ) * ε₁ / (2 : ℝ) ^ (s + 1) +
                (1 - ((s : ℝ) + 2) / (2 : ℝ) ^ (s + 1)) * γ))) := by ring
      _ = (Cbern * Cdyad0 * Cstep ^ (2 - 2 / (2 : ℝ) ^ s) *
            Cbase ^ ((2 : ℝ) ^ (-(s : ℝ)))) * δ ^ (-γm) := by rw [hδ_comb]
      _ ≤ Cbern * Cdyad0 * Cstep ^ 2 * Cbase ^ ((2 : ℝ) ^ (-(s : ℝ))) * δ ^ (-γm) := by gcongr
  calc (∫⁻ x : EuclideanSpace ℝ (Fin d),
          ∏ j : Fin d, weightedAvgLp pc rStar (multiscaleTopWeightExp d s)
            (fun y ↦ ∑ c ∈ S j, f j c y) x ^ (pc / (d : ℝ))) ^ (1 / pc)
      ≤ ENNReal.ofReal (Cbern * (r 0) ^ ((d : ℝ) / 2) * Cdyad0) * A 0 := htop_all
    _ ≤ ENNReal.ofReal (Cbern * (r 0) ^ ((d : ℝ) / 2) * Cdyad0) *
          (ENNReal.ofReal (Cstep ^ (2 - 2 / (2 : ℝ) ^ s) * Cbase ^ (1 / (2 : ℝ) ^ s) *
            δ ^ (-((s : ℝ) * ε₁ / (2 : ℝ) ^ (s + 1) +
              (1 - ((s : ℝ) + 2) / (2 : ℝ) ^ (s + 1)) * γ))) * X) :=
        mul_le_mul_right hA0 _
    _ = ENNReal.ofReal (Cbern * (r 0) ^ ((d : ℝ) / 2) * Cdyad0 *
          (Cstep ^ (2 - 2 / (2 : ℝ) ^ s) * Cbase ^ (1 / (2 : ℝ) ^ s) *
            δ ^ (-((s : ℝ) * ε₁ / (2 : ℝ) ^ (s + 1) +
              (1 - ((s : ℝ) + 2) / (2 : ℝ) ^ (s + 1)) * γ)))) * X := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (Cbern * Cdyad0 * Cstep ^ 2 * Cbase ^ ((2 : ℝ) ^ (-(s : ℝ))) *
          δ ^ (-γm)) * X :=
        mul_le_mul_left (ENNReal.ofReal_le_ofReal hfinal_const) _

/-- Uniform positive bound over `Fin s` for any monotone family of predicates. -/
private lemma exists_uniform_fin_bound {s : ℕ} (hs : 1 ≤ s) (P : Fin s → ℝ → Prop)
    (hmono : ∀ k C₁ C₂, C₁ ≤ C₂ → P k C₁ → P k C₂)
    (hex : ∀ k : Fin s, ∃ C > (0 : ℝ), P k C) :
    ∃ C > (0 : ℝ), ∀ k : Fin s, P k C := by
  classical
  choose C hC_pos hP using hex
  let M : ℝ := Finset.univ.sup' ⟨⟨0, hs⟩, Finset.mem_univ _⟩ C
  refine ⟨M, lt_of_lt_of_le (hC_pos ⟨0, hs⟩) (Finset.le_sup' C (Finset.mem_univ ⟨0, hs⟩)),
    fun k ↦ hmono k (C k) M (Finset.le_sup' C (Finset.mem_univ k)) (hP k)⟩

/-- **Multiscale ball-inflation bound**: assuming global critical decoupling with exponent `γ`,
`s` steps of continuous ball inflation bound the multilinear $L^{p_c}$ norm of weighted averages
at scale `r_*` with exponent `multiscaleExponent d s ε₁ γ`. -/
theorem multilinear_multiscale_bound {d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s)
    {ν ε₁ γ Cdec rStar : ℝ} (hν : 0 < ν) (hε₁ : 0 < ε₁) (hγ : 0 ≤ γ)
    (hCdec : 0 < Cdec) (hrStar : 1 ≤ rStar)
    (hdec : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      HasBallCapDecoupling d (ENNReal.ofReal (paraboloidCriticalReal d)) ρ
        (ENNReal.ofReal (Cdec * ρ ^ (-γ)))) :
    ∃ C > (0 : ℝ), ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      ∀ (S : Fin d → Finset (EuclideanSpace ℝ (Fin (d - 1)))),
        (∀ j, IsSeparatedBallCaps d δ (S j)) →
        (∀ g : Fin d → EuclideanSpace ℝ (Fin (d - 1)), (∀ j, g j ∈ S j) →
          ν ≤ |(dirMatrix (fun j ↦ paraboloidNormal (g j))).det|) →
        ∀ (f : Fin d → EuclideanSpace ℝ (Fin (d - 1)) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
          (∀ j, ∀ c ∈ S j, tsupport ((𝓕 (f j c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
              EuclideanSpace ℝ (Fin d) → ℂ) ⊆ paraboloidBallCap d c δ) →
          (∫⁻ x : EuclideanSpace ℝ (Fin d),
            ∏ j : Fin d, weightedAvgLp (paraboloidCriticalReal d) rStar
              (multiscaleTopWeightExp d s) (fun y ↦ ∑ c ∈ S j, f j c y) x ^
                (paraboloidCriticalReal d / (d : ℝ))) ^ (1 / paraboloidCriticalReal d) ≤
            ENNReal.ofReal (C * δ ^ (-multiscaleExponent d s ε₁ γ)) *
              ∏ j : Fin d, finsetL2Norm (S j)
                (fun c ↦ eLpNorm (f j c : EuclideanSpace ℝ (Fin d) → ℂ)
                  (ENNReal.ofReal (paraboloidCriticalReal d)) volume) ^
                    (1 / (d : ℝ)) := by
  have hd0 : 0 < d := by omega
  have hpc_ge2 : 2 ≤ paraboloidCriticalReal d := (paraboloidCriticalReal_gt_two hd).le
  have hγm_nn : 0 ≤ multiscaleExponent d s ε₁ γ := multiscaleExponent_nonneg d s hε₁.le hγ
  have hKcard_pos : 0 < (24 * (d : ℝ) ^ (1 / 2 : ℝ)) ^ (d - 1) := by positivity
  obtain ⟨Cbern, hCbern_pos, hbern⟩ := weightedAvgLp_bernstein_le (d := d)
    (show (0 : ℝ) < 6 by norm_num) hpc_ge2 (multiscaleWeightExp_gt_d d s 0)
    (show (d : ℝ) + paraboloidCriticalReal d * multiscaleWeightExp d s 0 / 2 <
        multiscaleTopWeightExp d s by dsimp only [multiscaleTopWeightExp]; linarith)
  obtain ⟨Cdyad0, hCdyad0_pos, hdyad0⟩ :=
    weightedAvgLp_two_sum_le_dyadic_orthog hd (multiscaleWeightExp_gt_d d s 0)
  obtain ⟨CdyadMax, hCdyadMax_pos, hdyad_max⟩ := exists_uniform_fin_bound hs
    (fun k C ↦ ∀ {ρ r : ℝ}, 0 < ρ → ρ ≤ 1 → ρ ^ (-(1 / 2 : ℝ)) ≤ r →
      ∀ (T : Finset (EuclideanSpace ℝ (Fin (d - 1)))),
        Set.InjOn (dyadicCell (dyadicLevel d ρ)) (T : Set (EuclideanSpace ℝ (Fin (d - 1)))) →
        ∀ (G : EuclideanSpace ℝ (Fin (d - 1)) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
          (∀ c ∈ T, tsupport ((𝓕 (G c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
              EuclideanSpace ℝ (Fin d) → ℂ) ⊆ paraboloidBallCap d c ρ) →
          ∀ x, weightedAvgLp 2 r (multiscaleWeightExp d s k.val) (fun y ↦ ∑ c ∈ T, G c y) x ≤
            ENNReal.ofReal C *
              finsetL2Norm T
                (fun c ↦ weightedAvgLp 2 r (multiscaleWeightExp d s k.val) (G c) x))
    (fun _ _ _ hle h {_ _} hρ0 hρ1 hr T hinj G hG x ↦
      (h hρ0 hρ1 hr T hinj G hG x).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hle) _))
    (fun k ↦ weightedAvgLp_two_sum_le_dyadic_orthog hd (multiscaleWeightExp_gt_d d s k.val))
  obtain ⟨CorthS, _hCorthS_pos, horthS⟩ :=
    weightedAvgLp_two_sum_le_orthog (d := d) (multiscaleWeightExp_gt_d d s s)
  obtain ⟨CorthMax, hCorthMax_pos, hCdyadMax_le, hCorthS_le⟩ :
      ∃ C > (0 : ℝ), CdyadMax ≤ C ∧ CorthS ≤ C :=
    ⟨max CdyadMax CorthS, lt_of_lt_of_le hCdyadMax_pos (le_max_left _ _),
      le_max_left _ _, le_max_right _ _⟩
  obtain ⟨CinfMax, hCinfMax_pos, hinf_all⟩ := exists_uniform_fin_bound hs
    (fun k C ↦ ∀ {r : ℝ}, 1 ≤ r →
      ∀ (T : Fin d → Finset (EuclideanSpace ℝ (Fin (d - 1)))),
        (∀ j, ∀ c ∈ T j, ‖c‖ ≤ 1) →
        (∀ j, ((T j).card : ℝ) ≤ (24 * (d : ℝ) ^ (1 / 2 : ℝ)) ^ (d - 1) * r ^ ((d : ℝ) - 1)) →
        (∀ g : Fin d → EuclideanSpace ℝ (Fin (d - 1)), (∀ j, g j ∈ T j) →
          ν ≤ |(dirMatrix (fun j ↦ paraboloidNormal (g j))).det|) →
        ∀ (F : Fin d → EuclideanSpace ℝ (Fin (d - 1)) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
          (∀ j, ∀ c ∈ T j,
            tsupport ((𝓕 (F j c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
                EuclideanSpace ℝ (Fin d) → ℂ) ⊆ paraboloidBallCap d c (r ^ (-(2 : ℝ)))) →
          multilinearAvgNorm (paraboloidInflationExp d) r
              (multiscaleWeightExp d s (k.val + 1) + 2 * (d : ℝ) + 2) T
              (fun j c ↦ (F j c : EuclideanSpace ℝ (Fin d) → ℂ)) ≤
            ENNReal.ofReal (C * r ^ ε₁) *
              multilinearAvgNorm (paraboloidInflationExp d) (r * r)
                (multiscaleWeightExp d s (k.val + 1)) T
                (fun j c ↦ (F j c : EuclideanSpace ℝ (Fin d) → ℂ)))
    (fun _ _ _ hle h {_} hr T hTn hTc hTd F hF ↦
      (h hr T hTn hTc hTd F hF).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hle (by positivity))) _))
    (fun k ↦ globalBallInflation hd hν hε₁ (multiscaleWeightExp_gt_d d s (k.val + 1)) hKcard_pos)
  obtain ⟨Mmax1, hMmax1_pos, hMass_le⟩ :
      ∃ M > (0 : ℝ), ∀ k ≤ s, ∀ e : ℝ, 0 ≤ e →
        polyWeightMass d (multiscaleWeightExp d s k) ^ e ≤ ENNReal.ofReal (M ^ e) := by
    obtain ⟨M0, hM0_pos, hM0⟩ := exists_uniform_fin_bound (Nat.succ_pos s)
      (fun k : Fin (s + 1) ↦ fun M : ℝ ↦
        (polyWeightMass d (multiscaleWeightExp d s k.val)).toReal ≤ M)
      (fun _ _ _ hle h ↦ h.trans hle)
      (fun k ↦ ⟨(polyWeightMass d (multiscaleWeightExp d s k.val)).toReal,
        ENNReal.toReal_pos (polyWeightMass_pos d _).ne'
          (polyWeightMass_ne_top (multiscaleWeightExp_gt_d d s k.val)), le_rfl⟩)
    refine ⟨M0, hM0_pos, fun k hk e he ↦ ?_⟩
    have hfin := polyWeightMass_ne_top (multiscaleWeightExp_gt_d d s k)
    have hpos := ENNReal.toReal_pos (polyWeightMass_pos d _).ne' hfin
    rw [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_rpow_of_nonneg hpos.le he]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hpos.le (hM0 ⟨k, by omega⟩) he)
  obtain ⟨Cbase, hCbase_pos, hCbase_eq⟩ : ∃ C > (0 : ℝ), C = Mmax1 ^ (1 / 2 : ℝ) :=
    ⟨Mmax1 ^ (1 / 2 : ℝ), by positivity, rfl⟩
  obtain ⟨Cstep, hCstep_ge1, hCstep_bound⟩ :
      ∃ C : ℝ, 1 ≤ C ∧
        Mmax1 ^ (1 / 2 - 1 / paraboloidInflationExp d) * CinfMax * CorthMax ^ (1 / 2 : ℝ) *
          (Mmax1 ^ (1 / paraboloidCriticalReal d) * Cdec) ^ (1 / 2 : ℝ) ≤ C :=
    ⟨max 1 (Mmax1 ^ (1 / 2 - 1 / paraboloidInflationExp d) * CinfMax * CorthMax ^ (1 / 2 : ℝ) *
      (Mmax1 ^ (1 / paraboloidCriticalReal d) * Cdec) ^ (1 / 2 : ℝ)),
      le_max_left _ _, le_max_right _ _⟩
  obtain ⟨δMin, hδMin_pos, hδMin_16, hδMin_rStar⟩ :
      ∃ δM > (0 : ℝ), δM ≤ (1 / 16 : ℝ) ∧ δM ≤ rStar ^ (-((2 : ℝ) ^ (s + 1))) :=
    ⟨min (1 / 16 : ℝ) (rStar ^ (-((2 : ℝ) ^ (s + 1)))), lt_min (by norm_num) (by positivity),
      min_le_left _ _, min_le_right _ _⟩
  obtain ⟨Cfinal, hCfinal_pos, hCmain_le, hCtriv_le⟩ :
      ∃ C > (0 : ℝ),
        Cbern * Cdyad0 * Cstep ^ 2 * Cbase ^ ((2 : ℝ) ^ (-(s : ℝ))) ≤ C ∧
        (polyWeightMass d (multiscaleTopWeightExp d s)).toReal ^ (1 / paraboloidCriticalReal d) *
          ((((d : ℝ) + 4) ^ (d - 1)) ^ (1 / 2 : ℝ)) *
          δMin ^ (-(((d - 1 : ℕ) : ℝ) / 4)) ≤ C := by
    have hcs : 0 < Cstep := by linarith
    have hm_pos : 0 < Cbern * Cdyad0 * Cstep ^ 2 * Cbase ^ ((2 : ℝ) ^ (-(s : ℝ))) := by positivity
    exact ⟨max (Cbern * Cdyad0 * Cstep ^ 2 * Cbase ^ ((2 : ℝ) ^ (-(s : ℝ))))
        ((polyWeightMass d (multiscaleTopWeightExp d s)).toReal ^ (1 / paraboloidCriticalReal d) *
          ((((d : ℝ) + 4) ^ (d - 1)) ^ (1 / 2 : ℝ)) *
          δMin ^ (-(((d - 1 : ℕ) : ℝ) / 4))),
      lt_of_lt_of_le hm_pos (le_max_left _ _), le_max_left _ _, le_max_right _ _⟩
  refine ⟨Cfinal, hCfinal_pos, fun {δ} hδ0 hδ1 S hS hdet f hf ↦ ?_⟩
  have hδ_nn : 0 ≤ δ ^ (-multiscaleExponent d s ε₁ γ) := by positivity
  by_cases hsmall : δ ≤ δMin
  · have hmain := multiscale_small_delta hd hs hν hε₁ hγ hCdec hrStar hδ0 hδ1
      (hsmall.trans hδMin_16) (hsmall.trans hδMin_rStar)
      hCbern_pos hCdyad0_pos hCorthMax_pos hCinfMax_pos hMmax1_pos
      hCstep_ge1 hCbase_pos hCbase_eq hCstep_bound hMass_le hbern hdyad0
      (fun k {_ _} hρ0 hρ1 hr T hinj G hG x ↦
        (hdyad_max k hρ0 hρ1 hr T hinj G hG x).trans
          (mul_le_mul_left (ENNReal.ofReal_le_ofReal hCdyadMax_le) _))
      (fun {_ _} hρ0 hr T hsep G hG x ↦
        (horthS hρ0 hr T hsep G hG x).trans
          (mul_le_mul_left (ENNReal.ofReal_le_ofReal hCorthS_le) _))
      hinf_all hdec S hS hdet f hf
    exact hmain.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hCmain_le hδ_nn)) _)
  · have htriv := multiscale_large_delta (s := s) hd hrStar hδMin_pos (lt_of_not_ge hsmall)
      hδ1 hγm_nn S hS f hf
    exact htriv.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hCtriv_le hδ_nn)) _)

end MultiscaleIteration

end MeasureTheory
