module

public import PaperLib.Optimization.FirstOrder.PhaseSynchronization

import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Leave-One-Out Contraction, Incoherence-Regularized GPM Basin, and Random Guess Bounds

Continuation of `PaperLib.Optimization.FirstOrder.PhaseSynchronization` covering:

1. **Adversarial column-correlation witness, basin contraction, LOO bounds, and uniform guess**:
   Zero-coordinate adversarial perturbation inside $B(z_s, \varepsilon \|z_s\|)$, basin modulus
   lower bounds and Lipschitz/phase-aligned contraction on `Optimization.gpmBasin`, leave-one-out
   `Optimization.zeroRowCol` perturbation bounds, and expected squared phase-distance bound
   $\le 2 n$ under `Optimization.uniformTorusMeasure`.
2. **General leave-one-out contraction principle**:
   Abstract leave-one-out meta-theorem on `Optimization.leaveOneOutBasin` in metric and complete
   metric spaces, geometric convergence to fixed points, and a concrete nontrivial $\mathbb{R}^2$
   witness with discontinuous outer dynamics.

## Main declarations

- `Optimization.exists_ball_mulVec_apply_eq_zero_of_large_col`,
  `Optimization.exists_hermitian_zeroDiag_ball_mulVec_eq_zero`, `Optimization.gpmBasin`,
  `Optimization.norm_mulVec_gt_half_of_mem_gpmBasin`,
  `Optimization.norm_gpmStep_sub_le_of_mem_gpmBasin`,
  `Optimization.phaseSyncDist_gpmStep_le_of_mem_gpmBasin`,
  `Optimization.norm_sub_zeroRowCol_mulVec_le`,
  `Optimization.phaseSyncDist_gpmStep_zeroRowCol_step_le`, `Optimization.uniformTorusMeasure`,
  `Optimization.integral_phaseSyncDist_sq_uniformTorusMeasure_le`.
- `Optimization.leaveOneOutBasin`, `Optimization.leaveOneOut_contraction`,
  `Optimization.leaveOneOut_cauchySeq_tendsto`, `Optimization.exists_leaveOneOut_r2_witness`.
-/

@[expose] public section

noncomputable section

open Filter Function Matrix MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator Topology

namespace Optimization

/-! ### 1. Adversarial correlation witness, basin contraction, LOO bounds, and uniform guess -/

section BasinAndLeaveOneOut

/-- Adversarial column-correlation perturbation: for any $z_s \in \mathrm{complexUnitTorus}\,n$
($n \ge 1$), Hermitian $W$, $0 < \varepsilon$, and column $w_k = W_{:,k}$ satisfying
$\langle w_k, z_s \rangle = 0$ and $\|w_k\| > 2 \sqrt{n} / \varepsilon$, the adversarial vector
$y = z_s - \eta w_k / \|w_k\|$ lies in $\mathrm{ball}(z_s, \varepsilon \|z_s\|)$ and satisfies
$((z_s z_s^* + W) y)_k = 0$. -/
theorem exists_ball_mulVec_apply_eq_zero_of_large_col {n : ℕ} (hn : 1 ≤ n)
    {z_s : EuclideanSpace ℂ (Fin n)} (hz_s : z_s ∈ complexUnitTorus n)
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : W.IsHermitian)
    (k : Fin n) {ε : ℝ} (hε0 : 0 < ε)
    (hw_orth : ⟪WithLp.toLp 2 (fun l ↦ W l k), z_s⟫_ℂ = 0)
    (hw_large : 2 * Real.sqrt n / ε < ‖WithLp.toLp 2 (fun l ↦ W l k)‖) :
    let C := Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W
    ∃ y ∈ Metric.ball z_s (ε * ‖z_s‖), (C *ᵥ y.ofLp) k = 0 := by
  intro C; set wk : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun l ↦ W l k
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn_pos
  have hzs_norm : ‖z_s‖ = Real.sqrt n := norm_eq_sqrt_of_mem_unitTorus hz_s
  have hwk_pos : 0 < ‖wk‖ := lt_trans (div_pos (mul_pos zero_lt_two hsqrt_pos) hε0) hw_large
  let u : EuclideanSpace ℂ (Fin n) := ((‖wk‖⁻¹ : ℝ) : ℂ) • wk
  have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hwk_pos.ne']
  have hW_col (y : EuclideanSpace ℂ (Fin n)) : (W *ᵥ y.ofLp) k = ⟪wk, y⟫_ℂ := by
    simp only [mulVec, dotProduct, PiLp.inner_apply, wk, RCLike.inner_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← hW.apply k l, Complex.star_def, mul_comm]
  have hwku : ⟪wk, u⟫_ℂ = (‖wk‖ : ℂ) := by
    change ⟪wk, ((‖wk‖⁻¹ : ℝ) : ℂ) • wk⟫_ℂ = (‖wk‖ : ℂ)
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
    change ((‖wk‖⁻¹ : ℝ) : ℂ) * ((‖wk‖ : ℂ) ^ 2) = (‖wk‖ : ℂ)
    rw [← Complex.ofReal_pow, sq, ← Complex.ofReal_mul, inv_mul_cancel_left₀ hwk_pos.ne']
  have hzsu : ⟪z_s, u⟫_ℂ = 0 := by
    change ⟪z_s, ((‖wk‖⁻¹ : ℝ) : ℂ) • wk⟫_ℂ = 0
    have hsw : ⟪z_s, wk⟫_ℂ = 0 := by
      rw [← inner_conj_symm]; change (starRingEnd ℂ) ⟪wk, z_s⟫_ℂ = 0; rw [hw_orth, map_zero]
    rw [inner_smul_right, hsw, mul_zero]
  let η : ℂ := (z_s k * (n : ℂ)) / (‖wk‖ : ℂ)
  let y : EuclideanSpace ℂ (Fin n) := z_s - η • u
  have h2_mul : 2 * Real.sqrt n < ‖wk‖ * ε := (div_lt_iff₀ hε0).1 hw_large
  have hη_bound : ‖η‖ < ε * ‖z_s‖ := by
    rw [norm_div, norm_mul, hz_s k, one_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg hwk_pos.le, hzs_norm, div_lt_iff₀ hwk_pos]
    have hn_sq : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt hn_pos.le).symm
    have hlt : Real.sqrt n < ε * ‖wk‖ := by linarith
    calc (n : ℝ) = Real.sqrt n * Real.sqrt n := hn_sq
      _ < (ε * ‖wk‖) * Real.sqrt n := mul_lt_mul_of_pos_right hlt hsqrt_pos
      _ = ε * Real.sqrt n * ‖wk‖ := by ring
  refine ⟨y, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, show y - z_s = -(η • u) by simp [y], norm_neg, norm_smul,
      hu_norm, mul_one]; exact hη_bound
  · have hzs_self : ⟪z_s, z_s⟫_ℂ = (n : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      change ((‖z_s‖ : ℂ) ^ 2) = (n : ℂ)
      rw [← Complex.ofReal_pow, norm_sq_eq_of_mem_unitTorus hz_s, Complex.ofReal_natCast]
    have hrank1 : (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) *ᵥ y.ofLp) k =
        z_s k * ⟪z_s, y⟫_ℂ := by
      simp only [mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply, PiLp.inner_apply,
        RCLike.inner_apply, Complex.star_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_; ring
    have hsplit : (C *ᵥ y.ofLp) k =
        (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) *ᵥ y.ofLp) k + (W *ᵥ y.ofLp) k := by
      simp [C, Matrix.add_mulVec]
    have hy1 : ⟪z_s, y⟫_ℂ = (n : ℂ) := by
      change ⟪z_s, z_s - η • u⟫_ℂ = _; rw [inner_sub_right, inner_smul_right, hzs_self, hzsu]
      ring
    have hy2 : ⟪wk, y⟫_ℂ = -(η * (‖wk‖ : ℂ)) := by
      change ⟪wk, z_s - η • u⟫_ℂ = _
      have hwz : ⟪wk, z_s⟫_ℂ = 0 := hw_orth
      rw [inner_sub_right, inner_smul_right, hwz, hwku, zero_sub]
    rw [hsplit, hrank1, hW_col y, hy1, hy2]
    have hwk_ne : ((‖wk‖ : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.2 hwk_pos.ne'
    dsimp [η]; rw [div_mul_cancel₀ _ hwk_ne, add_neg_cancel]

/-- Non-vacuity witness for `exists_ball_mulVec_apply_eq_zero_of_large_col` when $n \ge 3$ and
$0 < \varepsilon$. -/
theorem exists_hermitian_zeroDiag_ball_mulVec_eq_zero {n : ℕ} (hn : 3 ≤ n)
    {z_s : EuclideanSpace ℂ (Fin n)} (hz_s : z_s ∈ complexUnitTorus n)
    {ε : ℝ} (hε0 : 0 < ε) :
    ∃ W : Matrix (Fin n) (Fin n) ℂ, W.IsHermitian ∧ (∀ j : Fin n, W j j = 0) ∧
      ∃ y ∈ Metric.ball z_s (ε * ‖z_s‖),
        ((Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W) *ᵥ y.ofLp) ⟨0, by omega⟩ = 0 := by
  let r : ℝ := 2 * Real.sqrt n / ε + 1
  let k₀ : Fin n := ⟨0, by omega⟩
  let k₁ : Fin n := ⟨1, by omega⟩
  let k₂ : Fin n := ⟨2, by omega⟩
  have hk12 : k₁ ≠ k₂ := by simp [k₁, k₂]
  let a₁ : ℂ := (r : ℂ) * z_s k₁
  let a₂ : ℂ := -((r : ℂ) * z_s k₂)
  let g : StrictUpperFin n → Fin 1 → ℂ := fun p _ ↦
    if p.1 = (k₀, k₁) then star a₁ else if p.1 = (k₀, k₂) then star a₂ else 0
  let W := hermitianOfStrictUpper g
  have hW : W.IsHermitian := isHermitian_hermitianOfStrictUpper g
  have hW_diag (j : Fin n) : W j j = 0 := hermitianOfStrictUpper_apply_self g j
  have hcol (l : Fin n) : W l k₀ = if l = k₁ then a₁ else if l = k₂ then a₂ else 0 := by
    dsimp [W]
    rcases lt_trichotomy l k₀ with hlt | rfl | hgt
    · exact absurd hlt (Nat.not_lt_zero l.1)
    · have h01 : k₀ ≠ k₁ := by simp [k₀, k₁]
      have h02 : k₀ ≠ k₂ := by simp [k₀, k₂]
      simp [h01, h02]
    · rw [hermitianOfStrictUpper_apply_of_gt g hgt]
      by_cases hl1 : l = k₁
      · subst hl1; simp [g]
      · by_cases hl2 : l = k₂
        · subst hl2; simp [g, hk12.symm]
        · have hne1 : (k₀, l) ≠ (k₀, k₁) := fun h ↦ hl1 (Prod.mk.inj h).2
          have hne2 : (k₀, l) ≠ (k₀, k₂) := fun h ↦ hl2 (Prod.mk.inj h).2
          simp [g, hl1, hl2, hne1, hne2]
  have horth : ⟪WithLp.toLp 2 (fun l ↦ W l k₀), z_s⟫_ℂ = 0 := by
    rw [PiLp.inner_apply]
    have hsum : ∀ l : Fin n, ⟪W l k₀, z_s l⟫_ℂ =
        if l = k₁ then (r : ℂ) else if l = k₂ then -(r : ℂ) else 0 := by
      intro l; rw [hcol l]
      by_cases hl1 : l = k₁
      · subst hl1; simp only [↓reduceIte, RCLike.inner_apply, a₁, map_mul, Complex.conj_ofReal]
        have h1 : z_s k₁ * (starRingEnd ℂ) (z_s k₁) = 1 := by
          rw [Complex.mul_conj', hz_s k₁]; norm_num
        calc (z_s k₁ : ℂ) * (↑r * (starRingEnd ℂ) (z_s k₁))
            = ↑r * (z_s k₁ * (starRingEnd ℂ) (z_s k₁)) := by ring
          _ = ↑r := by rw [h1, mul_one]
      · by_cases hl2 : l = k₂
        · subst hl2; simp only [hl1, ↓reduceIte, RCLike.inner_apply, a₂, map_neg, map_mul,
            Complex.conj_ofReal]
          have h2 : z_s k₂ * (starRingEnd ℂ) (z_s k₂) = 1 := by
            rw [Complex.mul_conj', hz_s k₂]; norm_num
          calc (z_s k₂ : ℂ) * (-(↑r * (starRingEnd ℂ) (z_s k₂)))
              = -(↑r * (z_s k₂ * (starRingEnd ℂ) (z_s k₂))) := by ring
            _ = -↑r := by rw [h2, mul_one]
        · simp [hl1, hl2]
    simp_rw [hsum]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₁)]
    rw [← Finset.add_sum_erase (Finset.univ.erase k₁) _
      (Finset.mem_erase.2 ⟨hk12.symm, Finset.mem_univ k₂⟩)]
    have hrest : ∑ x ∈ (Finset.univ.erase k₁).erase k₂,
        (if x = k₁ then (r : ℂ) else if x = k₂ then -(r : ℂ) else 0) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hx2 : x ≠ k₂ := (Finset.mem_erase.1 hx).1
        have hx1 : x ≠ k₁ := (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1
        simp [hx1, hx2]
    simp [hk12.symm, hrest]
  have hwk_ge : r ≤ ‖WithLp.toLp 2 (fun l ↦ W l k₀)‖ := by
    have h1 := PiLp.norm_apply_le (WithLp.toLp 2 (fun l ↦ W l k₀)) k₁
    change ‖W k₁ k₀‖ ≤ _ at h1
    rw [hcol k₁, ite_eq_left rfl] at h1
    have ha1 : ‖a₁‖ = r := by
      simp [a₁, hz_s k₁, abs_of_pos (by positivity : 0 < r)]
    rwa [ha1] at h1
  obtain ⟨y, hy_mem, hy0⟩ := exists_ball_mulVec_apply_eq_zero_of_large_col (by omega) hz_s hW
    k₀ hε0 horth (by dsimp [r] at hwk_ge; linarith)
  exact ⟨W, hW, hW_diag, y, hy_mem, hy0⟩

/-- Incoherence-regularized neighborhood $\mathcal{N} = \{z \in B(z_s, \varepsilon \|z_s\|) \mid
\forall k,\, |\langle W_{:,k}, z \rangle| < \kappa n\}$. -/
def gpmBasin {n : ℕ} (z_s : EuclideanSpace ℂ (Fin n)) (W : Matrix (Fin n) (Fin n) ℂ)
    (ε κ : ℝ) : Set (EuclideanSpace ℂ (Fin n)) :=
  {z | ‖z - z_s‖ < ε * ‖z_s‖ ∧ ∀ k : Fin n, ‖∑ l : Fin n, star (W l k) * z l‖ < κ * (n : ℝ)}

theorem gpmBasin_def {n : ℕ} (z_s : EuclideanSpace ℂ (Fin n)) (W : Matrix (Fin n) (Fin n) ℂ)
    (ε κ : ℝ) :
    gpmBasin z_s W ε κ =
      {z | ‖z - z_s‖ < ε * ‖z_s‖ ∧
        ∀ k : Fin n, ‖∑ l : Fin n, star (W l k) * z l‖ < κ * (n : ℝ)} := rfl

@[simp, grind =]
theorem mem_gpmBasin_iff {n : ℕ} {z_s : EuclideanSpace ℂ (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℂ} {ε κ : ℝ} {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ gpmBasin z_s W ε κ ↔
      ‖z - z_s‖ < ε * ‖z_s‖ ∧ ∀ k : Fin n, ‖∑ l : Fin n, star (W l k) * z l‖ < κ * (n : ℝ) :=
  Iff.rfl

/-- Inside `gpmBasin z_s W ε κ` with $2\varepsilon + \varepsilon^2 + \kappa < 1/2$ ($n \ge 1$),
every coordinate $((z_s z_s^* + W) z)_k$ has modulus $> n / 2$. -/
theorem norm_mulVec_gt_half_of_mem_gpmBasin {n : ℕ} (hn : 1 ≤ n)
    {z_s : EuclideanSpace ℂ (Fin n)} (hz_s : z_s ∈ complexUnitTorus n)
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : W.IsHermitian)
    {ε κ : ℝ} (hsmall : 2 * ε + ε ^ 2 + κ < 1 / 2)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ gpmBasin z_s W ε κ) (k : Fin n) :
    (n : ℝ) / 2 < ‖((Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W) *ᵥ z.ofLp) k‖ := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hzs_norm : ‖z_s‖ = Real.sqrt n := norm_eq_sqrt_of_mem_unitTorus hz_s
  have hzs_pos : 0 < ‖z_s‖ := by rw [hzs_norm]; exact Real.sqrt_pos.2 hn_pos
  have hzs_sq : ‖z_s‖ ^ 2 = (n : ℝ) := norm_sq_eq_of_mem_unitTorus hz_s
  have hinner_diff : ‖⟪z_s, z - z_s⟫_ℂ‖ < ε * (n : ℝ) := by
    calc ‖⟪z_s, z - z_s⟫_ℂ‖ ≤ ‖z_s‖ * ‖z - z_s‖ := norm_inner_le_norm z_s (z - z_s)
      _ < ‖z_s‖ * (ε * ‖z_s‖) := mul_lt_mul_of_pos_left hz.1 hzs_pos
      _ = ε * (n : ℝ) := by rw [← hzs_sq]; ring
  have hW_row : (W *ᵥ z.ofLp) k = ∑ l : Fin n, star (W l k) * z l := by
    simp only [mulVec, dotProduct]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← hW.apply k l]
  have hzs_self : ⟪z_s, z_s⟫_ℂ = (n : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    change ((‖z_s‖ : ℂ) ^ 2) = (n : ℂ)
    rw [← Complex.ofReal_pow, norm_sq_eq_of_mem_unitTorus hz_s, Complex.ofReal_natCast]
  have h1 : (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) *ᵥ z.ofLp) k = z_s k * ⟪z_s, z⟫_ℂ := by
    simp only [mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply, PiLp.inner_apply,
      RCLike.inner_apply, Complex.star_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_; ring
  have hrank1 : (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) *ᵥ z.ofLp) k =
      z_s k * ((n : ℂ) + ⟪z_s, z - z_s⟫_ℂ) := by
    rw [h1, show ⟪z_s, z⟫_ℂ = ⟪z_s, z_s + (z - z_s)⟫_ℂ by rw [add_sub_cancel],
      inner_add_right, hzs_self]
  have hdecomp : ((Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W) *ᵥ z.ofLp) k =
      z_s k * (n : ℂ) + (z_s k * ⟪z_s, z - z_s⟫_ℂ + ∑ l : Fin n, star (W l k) * z l) := by
    rw [Matrix.add_mulVec, Pi.add_apply, hrank1, hW_row]; ring
  have htri := norm_sub_le (((Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W) *ᵥ z.ofLp) k)
    (z_s k * ⟪z_s, z - z_s⟫_ℂ + ∑ l : Fin n, star (W l k) * z l)
  have hsub : ((Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W) *ᵥ z.ofLp) k -
      (z_s k * ⟪z_s, z - z_s⟫_ℂ + ∑ l : Fin n, star (W l k) * z l) = z_s k * (n : ℂ) := by
    rw [hdecomp]; ring
  rw [hsub, norm_mul, hz_s k, one_mul, Complex.norm_natCast] at htri
  have herr : ‖z_s k * ⟪z_s, z - z_s⟫_ℂ + ∑ l : Fin n, star (W l k) * z l‖ <
      (ε + κ) * (n : ℝ) := by
    calc ‖z_s k * ⟪z_s, z - z_s⟫_ℂ + ∑ l : Fin n, star (W l k) * z l‖
          ≤ ‖z_s k * ⟪z_s, z - z_s⟫_ℂ‖ + ‖∑ l : Fin n, star (W l k) * z l‖ := norm_add_le _ _
      _ = ‖⟪z_s, z - z_s⟫_ℂ‖ + ‖∑ l : Fin n, star (W l k) * z l‖ := by
          rw [norm_mul, hz_s k, one_mul]
      _ < ε * (n : ℝ) + κ * (n : ℝ) := add_lt_add hinner_diff (hz.2 k)
      _ = (ε + κ) * (n : ℝ) := by ring
  have hhalf : (n : ℝ) / 2 ≤ (n : ℝ) - (ε + κ) * (n : ℝ) := by
    have hε_pos : 0 < ε := pos_of_mul_pos_left ((norm_nonneg _).trans_lt hz.1) hzs_pos.le
    have h1 : ε + κ ≤ 1 / 2 := by linarith [sq_nonneg ε]
    nlinarith
  linarith

private lemma norm_proj_sub_proj_le_two_div {a b : ℂ} {r : ℝ} (hr : 0 < r)
    (ha : r < ‖a‖) (hb : r < ‖b‖) :
    ‖((‖a‖⁻¹ : ℝ) : ℂ) * a - ((‖b‖⁻¹ : ℝ) : ℂ) * b‖ ≤ (2 / r) * ‖a - b‖ := by
  have ha0 : 0 < ‖a‖ := lt_trans hr ha; have hb0 : 0 < ‖b‖ := lt_trans hr hb
  let ua : ℂ := ((‖a‖⁻¹ : ℝ) : ℂ) * a; let ub : ℂ := ((‖b‖⁻¹ : ℝ) : ℂ) * b
  have hub : ‖ub‖ = 1 := by simp [ub, inv_mul_cancel₀ hb0.ne']
  have hdecomp : a - b = (‖a‖ : ℂ) * (ua - ub) + (((‖a‖ - ‖b‖ : ℝ) : ℂ) * ub) := by
    have ha_eq : (‖a‖ : ℂ) * ua = a := by
      simp only [ua, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha0.ne',
        Complex.ofReal_one, one_mul]
    have hb_eq : (‖b‖ : ℂ) * ub = b := by
      simp only [ub, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hb0.ne',
        Complex.ofReal_one, one_mul]
    calc a - b = (‖a‖ : ℂ) * ua - (‖b‖ : ℂ) * ub := by rw [ha_eq, hb_eq]
      _ = (‖a‖ : ℂ) * (ua - ub) + (((‖a‖ - ‖b‖ : ℝ) : ℂ) * ub) := by push_cast; ring
  have h1 : (‖a‖ : ℝ) * ‖ua - ub‖ = ‖(‖a‖ : ℂ) * (ua - ub)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0.le]
  have hsub : (‖a‖ : ℂ) * (ua - ub) = (a - b) - (((‖a‖ - ‖b‖ : ℝ) : ℂ) * ub) := by
    rw [hdecomp]; ring
  have h2 : ‖(((‖a‖ - ‖b‖ : ℝ) : ℂ) * ub)‖ ≤ ‖a - b‖ := by
    rw [norm_mul, hub, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact abs_norm_sub_norm_le a b
  have h3 : ‖a‖ * ‖ua - ub‖ ≤ 2 * ‖a - b‖ := by
    calc ‖a‖ * ‖ua - ub‖ = ‖(‖a‖ : ℂ) * (ua - ub)‖ := h1
      _ = ‖(a - b) - (((‖a‖ - ‖b‖ : ℝ) : ℂ) * ub)‖ := by rw [hsub]
      _ ≤ ‖a - b‖ + ‖(((‖a‖ - ‖b‖ : ℝ) : ℂ) * ub)‖ := norm_sub_le _ _
      _ ≤ ‖a - b‖ + ‖a - b‖ := add_le_add le_rfl h2
      _ = 2 * ‖a - b‖ := by ring
  have h5 : r * ‖ua - ub‖ ≤ 2 * ‖a - b‖ :=
    (mul_le_mul_of_nonneg_right ha.le (norm_nonneg _)).trans h3
  rw [show (2 / r) * ‖a - b‖ = (2 * ‖a - b‖) / r by ring]; exact (le_div_iff₀ hr).2 (by linarith)

private lemma norm_gpmStep_sub_le_of_lower_bound {n : ℕ} (hn : 1 ≤ n)
    (A B : Matrix (Fin n) (Fin n) ℂ) (x y : EuclideanSpace ℂ (Fin n))
    (hx : ∀ k : Fin n, (n : ℝ) / 2 < ‖(A *ᵥ x.ofLp) k‖)
    (hy : ∀ k : Fin n, (n : ℝ) / 2 < ‖(B *ᵥ y.ofLp) k‖) :
    ‖gpmStep A x - gpmStep B y‖ ≤
      (4 / (n : ℝ)) * ‖WithLp.toLp 2 (A *ᵥ x.ofLp - B *ᵥ y.ofLp)‖ := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : 0 < (n : ℝ) / 2 := by linarith
  have hcoord (k : Fin n) :
      ‖(gpmStep A x - gpmStep B y) k‖ ≤ (4 / (n : ℝ)) * ‖(A *ᵥ x.ofLp - B *ᵥ y.ofLp) k‖ := by
    have hne : (A *ᵥ x.ofLp) k ≠ 0 := norm_pos_iff.1 (lt_trans hr (hx k))
    have hne' : (B *ᵥ y.ofLp) k ≠ 0 := norm_pos_iff.1 (lt_trans hr (hy k))
    change ‖gpmStep A x k - gpmStep B y k‖ ≤ _
    rw [gpmStep_apply, gpmStep_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne')]
    have hproj := norm_proj_sub_proj_le_two_div hr (hx k) (hy k)
    rwa [show (2 / ((n : ℝ) / 2)) = 4 / (n : ℝ) by ring] at hproj
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
  have hsum : ∑ k : Fin n, ‖(gpmStep A x - gpmStep B y) k‖ ^ 2 ≤
      ((4 / (n : ℝ)) * ‖WithLp.toLp 2 (A *ᵥ x.ofLp - B *ᵥ y.ofLp)‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hcoord k) 2
  exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (by positivity))

/-- Lipschitz bound for `gpmStep C` on `gpmBasin z_s W ε κ`. -/
theorem norm_gpmStep_sub_le_of_mem_gpmBasin {n : ℕ} (hn : 1 ≤ n)
    {z_s : EuclideanSpace ℂ (Fin n)} (hz_s : z_s ∈ complexUnitTorus n)
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : W.IsHermitian)
    {ε κ : ℝ} (hsmall : 2 * ε + ε ^ 2 + κ < 1 / 2)
    {y y' : EuclideanSpace ℂ (Fin n)}
    (hy : y ∈ gpmBasin z_s W ε κ) (hy' : y' ∈ gpmBasin z_s W ε κ) :
    let C := Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W
    ‖gpmStep C y - gpmStep C y'‖ ≤ (4 / (n : ℝ)) * ‖WithLp.toLp 2 (C *ᵥ (y - y').ofLp)‖ := by
  intro C; have h := norm_gpmStep_sub_le_of_lower_bound hn C C y y'
    (norm_mulVec_gt_half_of_mem_gpmBasin hn hz_s hW hsmall hy)
    (norm_mulVec_gt_half_of_mem_gpmBasin hn hz_s hW hsmall hy')
  simpa [Matrix.mulVec_sub] using h

/-- Phase-aligned GPM Lipschitz bound on `gpmBasin z_s W ε κ`. -/
theorem phaseSyncDist_gpmStep_le_of_mem_gpmBasin {n : ℕ} (hn : 1 ≤ n)
    {z_s : EuclideanSpace ℂ (Fin n)} (hz_s : z_s ∈ complexUnitTorus n)
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : W.IsHermitian)
    {ε κ : ℝ} (hsmall : 2 * ε + ε ^ 2 + κ < 1 / 2)
    {y y' : EuclideanSpace ℂ (Fin n)}
    (hy : y ∈ gpmBasin z_s W ε κ) (hy' : y' ∈ gpmBasin z_s W ε κ) :
    let C := Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W
    phaseSyncDist (gpmStep C y) (gpmStep C y') ≤
      ((4 * ‖W‖ / (n : ℝ)) + 4) * phaseSyncDist y y' := by
  intro C; have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨α, -, hα⟩ := exists_norm_sub_exp_smul_eq_phaseSyncDist y y'
  let u : ℂ := Complex.exp ((α : ℂ) * Complex.I)
  have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I α
  have hCy := norm_mulVec_gt_half_of_mem_gpmBasin hn hz_s hW hsmall hy
  have hCy' := norm_mulVec_gt_half_of_mem_gpmBasin hn hz_s hW hsmall hy'
  have hCy'_ne (k : Fin n) : (C *ᵥ y'.ofLp) k ≠ 0 :=
    norm_pos_iff.1 (lt_trans (by positivity) (hCy' k))
  have hrot_step : u • gpmStep C y' = gpmStep C (u • y') := by
    rw [gpmStep_def, gpmStep_def, ← torusProj_phase_equiv hu hCy'_ne]
    congr 1; ext k; simp [Matrix.mulVec_smul]
  have hle_phase : phaseSyncDist (gpmStep C y) (gpmStep C y') ≤
      ‖gpmStep C y - gpmStep C (u • y')‖ := by
    rw [← hrot_step]; exact phaseSyncDist_le_norm_sub_exp_smul _ _ α
  have hCy'_rot (k : Fin n) : (n : ℝ) / 2 < ‖(C *ᵥ (u • y').ofLp) k‖ := by
    have hmul : (C *ᵥ (u • y').ofLp) k = u * (C *ᵥ y'.ofLp) k := by simp [Matrix.mulVec_smul]
    rw [hmul, norm_mul, hu, one_mul]; exact hCy' k
  have hstep := norm_gpmStep_sub_le_of_lower_bound hn C C y (u • y') hCy hCy'_rot
  have hdiff_eq : C *ᵥ y.ofLp - C *ᵥ (u • y').ofLp = C *ᵥ (y - u • y').ofLp := by
    rw [← Matrix.mulVec_sub]; rfl
  rw [hdiff_eq] at hstep
  have hC_op : ‖WithLp.toLp 2 (C *ᵥ (y - u • y').ofLp)‖ ≤ ((n : ℝ) + ‖W‖) * ‖y - u • y'‖ := by
    have hrank1 : ‖WithLp.toLp 2
        (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) *ᵥ (y - u • y').ofLp)‖ ≤
        (n : ℝ) * ‖y - u • y'‖ := by
      have heq : WithLp.toLp 2
          (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) *ᵥ (y - u • y').ofLp) =
          ⟪z_s, y - u • y'⟫_ℂ • z_s := by
        ext k
        simp only [mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply, PiLp.inner_apply,
          PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, Complex.star_def, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ ?_; ring
      rw [heq, norm_smul, norm_eq_sqrt_of_mem_unitTorus hz_s]
      calc ‖⟪z_s, y - u • y'⟫_ℂ‖ * Real.sqrt n
            ≤ (‖z_s‖ * ‖y - u • y'‖) * Real.sqrt n :=
              mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (Real.sqrt_nonneg _)
        _ = (Real.sqrt n * Real.sqrt n) * ‖y - u • y'‖ := by
            rw [norm_eq_sqrt_of_mem_unitTorus hz_s]; ring
        _ = (n : ℝ) * ‖y - u • y'‖ := by rw [Real.mul_self_sqrt hn_pos.le]
    have hW_mul : ‖WithLp.toLp 2 (W *ᵥ (y - u • y').ofLp)‖ ≤ ‖W‖ * ‖y - u • y'‖ :=
      W.l2_opNorm_mulVec (y - u • y')
    have hsplit : WithLp.toLp 2 (C *ᵥ (y - u • y').ofLp) =
        WithLp.toLp 2 (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) *ᵥ (y - u • y').ofLp) +
          WithLp.toLp 2 (W *ᵥ (y - u • y').ofLp) := by ext k; simp [C, Matrix.add_mulVec]
    rw [hsplit]
    calc ‖WithLp.toLp 2 (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) *ᵥ (y - u • y').ofLp) +
          WithLp.toLp 2 (W *ᵥ (y - u • y').ofLp)‖
        ≤ (n : ℝ) * ‖y - u • y'‖ + ‖W‖ * ‖y - u • y'‖ :=
          (norm_add_le _ _).trans (add_le_add hrank1 hW_mul)
      _ = ((n : ℝ) + ‖W‖) * ‖y - u • y'‖ := by ring
  have hmul_le : (4 / (n : ℝ)) * ‖WithLp.toLp 2 (C *ᵥ (y - u • y').ofLp)‖ ≤
      (4 / (n : ℝ)) * (((n : ℝ) + ‖W‖) * ‖y - u • y'‖) :=
    mul_le_mul_of_nonneg_left hC_op (by positivity)
  have hrhs : (4 / (n : ℝ)) * (((n : ℝ) + ‖W‖) * ‖y - u • y'‖) =
      ((4 * ‖W‖ / (n : ℝ)) + 4) * phaseSyncDist y y' := by
    rw [hα]; have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'; field_simp; ring
  exact hle_phase.trans (hstep.trans (hmul_le.trans_eq hrhs))

/-- Deterministic leave-one-out perturbation norm bound:
`‖toLp 2 ((W - zeroRowCol W k) *ᵥ z.ofLp)‖ ≤ ‖⟪W_{:,k}, z⟫_ℂ‖ + ‖W_{:,k}‖ * ‖z k‖`. -/
theorem norm_sub_zeroRowCol_mulVec_le {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : W.IsHermitian) (k : Fin n) (z : EuclideanSpace ℂ (Fin n)) :
    let wk : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun l ↦ W l k
    ‖WithLp.toLp 2 ((W - zeroRowCol W k) *ᵥ z.ofLp)‖ ≤ ‖⟪wk, z⟫_ℂ‖ + ‖wk‖ * ‖z k‖ := by
  intro wk; let a : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single k ⟪wk, z⟫_ℂ
  let b : EuclideanSpace ℂ (Fin n) :=
    WithLp.toLp 2 fun i ↦ if i = k then (0 : ℂ) else z k * W i k
  have hsplit : WithLp.toLp 2 ((W - zeroRowCol W k) *ᵥ z.ofLp) = a + b := by
    ext i
    simp only [PiLp.add_apply, a, b, PiLp.single_apply, mulVec, dotProduct, Matrix.sub_apply,
      zeroRowCol_apply]
    by_cases hik : i = k
    · subst hik; simp only [↓reduceIte, add_zero, PiLp.inner_apply, wk, RCLike.inner_apply,
        true_or, sub_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hW.apply i j, Complex.star_def, mul_comm]
    · simp only [hik, ↓reduceIte, zero_add, false_or]
      have hsum : (∑ j : Fin n, (W i j - if j = k then 0 else W i j) * z j) = W i k * z k := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
        have htail : ∑ j ∈ Finset.univ.erase k,
            (W i j - if j = k then 0 else W i j) * z j = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
        simp [htail]
      rw [hsum, mul_comm]
  have ha : ‖a‖ = ‖⟪wk, z⟫_ℂ‖ := by simp [a, PiLp.norm_single]
  have hb : ‖b‖ ≤ ‖wk‖ * ‖z k‖ := by
    rw [← Real.sqrt_sq (norm_nonneg b), EuclideanSpace.norm_sq_eq]
    have hsum : ∑ i : Fin n, ‖b i‖ ^ 2 ≤ (‖wk‖ * ‖z k‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      change ‖if i = k then (0 : ℂ) else z k * W i k‖ ^ 2 ≤ ‖wk i‖ ^ 2 * ‖z k‖ ^ 2
      split_ifs
      · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        positivity
      · simp only [wk, norm_mul, mul_pow]; ring_nf; rfl
    exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (by positivity))
  rw [hsplit]; exact (norm_add_le a b).trans (add_le_add ha.le hb)

/-- Leave-one-out step perturbation bound between $C = z_s z_s^* + W$ and
$C^{(k)} = z_s z_s^* + W^{(k)}$. -/
theorem phaseSyncDist_gpmStep_zeroRowCol_step_le {n : ℕ} (hn : 1 ≤ n)
    {z_s : EuclideanSpace ℂ (Fin n)} (hz_s : z_s ∈ complexUnitTorus n)
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : W.IsHermitian)
    {ε κ : ℝ} (hsmall : 2 * ε + ε ^ 2 + κ < 1 / 2)
    (k : Fin n) {y : EuclideanSpace ℂ (Fin n)}
    (hy : y ∈ gpmBasin z_s W ε κ) (hy_k : y ∈ gpmBasin z_s (zeroRowCol W k) ε κ) :
    let C := Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W
    let Ck := Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + zeroRowCol W k
    let wk : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun l ↦ W l k
    phaseSyncDist (gpmStep C y) (gpmStep Ck y) ≤
      (4 / (n : ℝ)) * (‖⟪wk, y⟫_ℂ‖ + ‖wk‖ * ‖y k‖) := by
  intro C Ck wk
  have hnorm_diff := norm_gpmStep_sub_le_of_lower_bound hn C Ck y y
    (norm_mulVec_gt_half_of_mem_gpmBasin hn hz_s hW hsmall hy)
    (norm_mulVec_gt_half_of_mem_gpmBasin hn hz_s (IsHermitian.zeroRowCol hW k) hsmall hy_k)
  have hCCk : C *ᵥ y.ofLp - Ck *ᵥ y.ofLp = (W - zeroRowCol W k) *ᵥ y.ofLp := by
    rw [← Matrix.sub_mulVec]; simp [C, Ck]
  rw [hCCk] at hnorm_diff
  have hbd : (4 / (n : ℝ)) * ‖WithLp.toLp 2 ((W - zeroRowCol W k) *ᵥ y.ofLp)‖ ≤
      (4 / (n : ℝ)) * (‖⟪wk, y⟫_ℂ‖ + ‖wk‖ * ‖y k‖) :=
    mul_le_mul_of_nonneg_left (norm_sub_zeroRowCol_mulVec_le hW k y) (by positivity)
  exact (phaseSyncDist_le_norm_sub _ _).trans (hnorm_diff.trans hbd)

/-- Uniform probability measure on `complexUnitTorus n` from `uniformSphereMeasure ℂ`. -/
def uniformTorusMeasure (n : ℕ) : Measure (EuclideanSpace ℂ (Fin n)) :=
  (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformSphereMeasure ℂ).map
    fun x : Fin n → sphere (0 : ℂ) 1 ↦ WithLp.toLp 2 fun k ↦ (x k : ℂ)

theorem uniformTorusMeasure_def (n : ℕ) :
    uniformTorusMeasure n =
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformSphereMeasure ℂ).map
        fun x : Fin n → sphere (0 : ℂ) 1 ↦ WithLp.toLp 2 fun k ↦ (x k : ℂ) := rfl

private lemma measurable_torusEmbed (n : ℕ) :
    Measurable fun x : Fin n → sphere (0 : ℂ) 1 ↦
      (WithLp.toLp 2 fun k ↦ (x k : ℂ) : EuclideanSpace ℂ (Fin n)) :=
  (WithLp.measurable_toLp 2 (Fin n → ℂ)).comp
    (measurable_pi_iff.2 fun k ↦ measurable_subtype_coe.comp (measurable_pi_apply k))

instance isProbabilityMeasure_uniformTorusMeasure (n : ℕ) :
    IsProbabilityMeasure (uniformTorusMeasure n) := by rw [uniformTorusMeasure_def]; infer_instance

/-- Uniform-torus random guess bound:
`∫ z, phaseSyncDist z z_s ^ 2 ∂uniformTorusMeasure n ≤ 2 * n`. -/
theorem integral_phaseSyncDist_sq_uniformTorusMeasure_le (n : ℕ)
    {z_s : EuclideanSpace ℂ (Fin n)} (hz_s : z_s ∈ complexUnitTorus n) :
    ∫ z, phaseSyncDist z z_s ^ 2 ∂uniformTorusMeasure n ≤ 2 * (n : ℝ) := by
  have hle_euclid (z : EuclideanSpace ℂ (Fin n)) : phaseSyncDist z z_s ^ 2 ≤ ‖z - z_s‖ ^ 2 :=
    pow_le_pow_left₀ (phaseSyncDist_nonneg z z_s) (phaseSyncDist_le_norm_sub z z_s) 2
  have hcont_dist : Continuous fun z : EuclideanSpace ℂ (Fin n) ↦ phaseSyncDist z z_s ^ 2 := by
    have h1 : Continuous fun z : EuclideanSpace ℂ (Fin n) ↦ phaseSyncDist z z_s := by
      refine continuous_iff_continuousAt.2 fun z₀ ↦ Metric.continuousAt_iff.2 fun ε hε ↦ ?_
      refine ⟨ε, hε, fun {z} hz ↦ ?_⟩
      have h12 := phaseSyncDist_triangle z z₀ z_s
      have h21 := phaseSyncDist_triangle z₀ z z_s
      have hzz₀ : phaseSyncDist z z₀ < ε :=
        (phaseSyncDist_le_norm_sub z z₀).trans_lt (by simpa [dist_eq_norm] using hz)
      have hz₀z : phaseSyncDist z₀ z < ε := by rw [phaseSyncDist_symm]; exact hzz₀
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    exact h1.pow 2
  have hae_torus : ∀ᵐ z ∂uniformTorusMeasure n, z ∈ complexUnitTorus n := by
    have hmeas : MeasurableSet (complexUnitTorus n) := (isClosed_unitTorus n).measurableSet
    have hae : ∀ᵐ x ∂Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.uniformSphereMeasure ℂ),
        (WithLp.toLp 2 fun k ↦ (x k : ℂ)) ∈ complexUnitTorus n :=
      Eventually.of_forall fun x k ↦ by
        change ‖(x k : ℂ)‖ = 1; exact mem_sphere_zero_iff_norm.1 (x k).2
    exact (ae_map_iff (measurable_torusEmbed n).aemeasurable hmeas).2 hae
  have hbound_ae : ∀ᵐ z ∂uniformTorusMeasure n, ‖phaseSyncDist z z_s ^ 2‖ ≤ 4 * (n : ℝ) := by
    filter_upwards [hae_torus] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h3 : ‖z - z_s‖ ≤ 2 * Real.sqrt n := (norm_sub_le z z_s).trans_eq
      (by rw [norm_eq_sqrt_of_mem_unitTorus hz, norm_eq_sqrt_of_mem_unitTorus hz_s]; ring)
    have hsq := pow_le_pow_left₀ (phaseSyncDist_nonneg z z_s)
      ((phaseSyncDist_le_norm_sub z z_s).trans h3) 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at hsq; linarith
  have hint_phase : Integrable (fun z ↦ phaseSyncDist z z_s ^ 2) (uniformTorusMeasure n) :=
    (integrable_const (4 * (n : ℝ))).mono' hcont_dist.aestronglyMeasurable hbound_ae
  have hbound_euclid : ∀ᵐ z ∂uniformTorusMeasure n, ‖‖z - z_s‖ ^ 2‖ ≤ 4 * (n : ℝ) := by
    filter_upwards [hae_torus] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h3 : ‖z - z_s‖ ≤ 2 * Real.sqrt n := (norm_sub_le z z_s).trans_eq
      (by rw [norm_eq_sqrt_of_mem_unitTorus hz, norm_eq_sqrt_of_mem_unitTorus hz_s]; ring)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h3 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at hsq; linarith
  have hcont_euclid : Continuous fun z : EuclideanSpace ℂ (Fin n) ↦ ‖z - z_s‖ ^ 2 := by fun_prop
  have hint_euclid : Integrable (fun z ↦ ‖z - z_s‖ ^ 2) (uniformTorusMeasure n) :=
    (integrable_const (4 * (n : ℝ))).mono' hcont_euclid.aestronglyMeasurable hbound_euclid
  have hmono : ∫ z, phaseSyncDist z z_s ^ 2 ∂uniformTorusMeasure n ≤
      ∫ z, ‖z - z_s‖ ^ 2 ∂uniformTorusMeasure n := integral_mono hint_phase hint_euclid hle_euclid
  have hcoord_int (k : Fin n) : ∫ z, ‖z k - z_s k‖ ^ 2 ∂uniformTorusMeasure n = 2 := by
    let μc := TauCeti.Probability.uniformSphereMeasure ℂ
    have hmean : ∫ w : sphere (0 : ℂ) 1, (w : ℂ) ∂μc = 0 :=
      TauCeti.Probability.integral_coe_uniformSphereMeasure
    have hsub_int : ∫ w : sphere (0 : ℂ) 1, ‖(w : ℂ) - z_s k‖ ^ 2 ∂μc = 2 := by
      have hident (w : sphere (0 : ℂ) 1) :
          ‖(w : ℂ) - z_s k‖ ^ 2 = 2 - 2 * ((w : ℂ) * star (z_s k)).re := by
        have hw1 : ‖(w : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.1 w.2
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
          Complex.normSq_eq_norm_sq, hw1, hz_s k]
        have hconj : (starRingEnd ℂ) (z_s k) = star (z_s k) := rfl
        rw [hconj]; ring
      simp_rw [hident]
      have hcoe_int : Integrable (fun w : sphere (0 : ℂ) 1 ↦ (w : ℂ)) μc :=
        (TauCeti.Probability.memLp_coe_uniformSphereMeasure (E := ℂ) 1).integrable le_rfl
      have hlin_int : Integrable (fun w : sphere (0 : ℂ) 1 ↦ 2 * ((w : ℂ) * star (z_s k)).re) μc :=
        (hcoe_int.mul_const (star (z_s k))).re.const_mul 2
      rw [integral_sub (integrable_const 2) hlin_int, integral_const, smul_eq_mul,
        probReal_univ, one_mul, integral_const_mul]
      have hre0 : ∫ w : sphere (0 : ℂ) 1, ((w : ℂ) * star (z_s k)).re ∂μc = 0 := by
        have hre_eq : ∫ w : sphere (0 : ℂ) 1, ((w : ℂ) * star (z_s k)).re ∂μc =
            (∫ w : sphere (0 : ℂ) 1, (w : ℂ) * star (z_s k) ∂μc).re :=
          integral_re (hcoe_int.mul_const (star (z_s k)))
        rw [hre_eq, integral_mul_const, hmean, zero_mul, Complex.zero_re]
      rw [hre0, mul_zero, sub_zero]
    rw [uniformTorusMeasure_def,
      integral_map (measurable_torusEmbed n).aemeasurable
        (by fun_prop : Continuous fun z : EuclideanSpace ℂ (Fin n) ↦
          ‖z k - z_s k‖ ^ 2).aestronglyMeasurable]
    have mp := MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ μc) k
    have hm_g : AEStronglyMeasurable (fun w : sphere (0 : ℂ) 1 ↦ ‖(w : ℂ) - z_s k‖ ^ 2) μc :=
      (by fun_prop : Continuous fun w : sphere (0 : ℂ) 1 ↦
        ‖(w : ℂ) - z_s k‖ ^ 2).aestronglyMeasurable
    have hcomp : ∫ x : Fin n → sphere (0 : ℂ) 1, ‖(x k : ℂ) - z_s k‖ ^ 2 ∂Measure.pi (fun _ ↦ μc) =
        ∫ w : sphere (0 : ℂ) 1, ‖(w : ℂ) - z_s k‖ ^ 2 ∂((Measure.pi fun _ : Fin n ↦ μc).map
          (Function.eval k)) :=
      (integral_map (measurable_pi_apply k).aemeasurable
        (by rw [mp.map_eq]; exact hm_g)).symm
    have heq_pi : ∫ x : Fin n → sphere (0 : ℂ) 1, ‖(x k : ℂ) - z_s k‖ ^ 2 ∂Measure.pi (fun _ ↦ μc) =
        ∫ w : sphere (0 : ℂ) 1, ‖(w : ℂ) - z_s k‖ ^ 2 ∂μc := by rw [hcomp, mp.map_eq]
    simpa [WithLp.toLp] using heq_pi.trans hsub_int
  have hsum_euclid : ∫ z, ‖z - z_s‖ ^ 2 ∂uniformTorusMeasure n = 2 * (n : ℝ) := by
    have heq (z : EuclideanSpace ℂ (Fin n)) : ‖z - z_s‖ ^ 2 = ∑ k : Fin n, ‖z k - z_s k‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; rfl
    simp_rw [heq]
    have hint_k (k : Fin n) :
        Integrable (fun z : EuclideanSpace ℂ (Fin n) ↦ ‖z k - z_s k‖ ^ 2)
          (uniformTorusMeasure n) := by
      refine (integrable_const (4 : ℝ)).mono'
        (by fun_prop : Continuous fun z : EuclideanSpace ℂ (Fin n) ↦
          ‖z k - z_s k‖ ^ 2).aestronglyMeasurable ?_
      filter_upwards [hae_torus] with z hz
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : ‖z k - z_s k‖ ≤ 2 := (norm_sub_le _ _).trans_eq (by rw [hz k, hz_s k]; norm_num)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
      norm_num at hsq ⊢; exact hsq
    rw [integral_finsetSum Finset.univ fun k _ ↦ hint_k k]
    simp_rw [hcoord_int, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  exact hmono.trans_eq hsum_euclid

end BasinAndLeaveOneOut

/-! ### 2. General Leave-One-Out Contraction Principle -/

section GeneralLeaveOneOut

/-- Regularized basin $\mathcal{N} = \{z \in \Omega \mid \forall k,\, F_k(z) < 1\}$. -/
def leaveOneOutBasin {E : Type*} (K : ℕ) (Ω : Set E) (F : Fin K → E → ℝ) : Set E :=
  {z ∈ Ω | ∀ k : Fin K, F k z < 1}

theorem leaveOneOutBasin_def {E : Type*} (K : ℕ) (Ω : Set E) (F : Fin K → E → ℝ) :
    leaveOneOutBasin K Ω F = {z ∈ Ω | ∀ k : Fin K, F k z < 1} := rfl

@[simp, grind =]
theorem mem_leaveOneOutBasin_iff {E : Type*} {K : ℕ} {Ω : Set E} {F : Fin K → E → ℝ} {z : E} :
    z ∈ leaveOneOutBasin K Ω F ↔ z ∈ Ω ∧ ∀ k : Fin K, F k z < 1 := Iff.rfl

/-- General deterministic leave-one-out contraction principle on a metric space. -/
theorem leaveOneOut_contraction {E : Type*} [MetricSpace E] {K : ℕ}
    {Ω : Set E} {T : E → E} {T_aux : Fin K → E → E} {F : Fin K → E → ℝ}
    {ρ_T : ℝ} (hρ_T : 0 ≤ ρ_T) {ρ_F : Fin K → ℝ}
    (hT_lip : ∀ x ∈ leaveOneOutBasin K Ω F, ∀ y ∈ leaveOneOutBasin K Ω F,
      dist (T x) (T y) ≤ ρ_T * dist x y)
    (hF_lip : ∀ k : Fin K, ∀ x y, x ∈ Ω → y ∈ leaveOneOutBasin K Ω F →
      |F k x - F k y| ≤ ρ_F k * dist x y)
    {z : ℕ → E} {z_aux : Fin K → ℕ → E} {ε : Fin K → ℕ → ℝ}
    (hz_step : ∀ t : ℕ, z (t + 1) = T (z t))
    (hz_aux_step : ∀ k : Fin K, ∀ t : ℕ, z_aux k (t + 1) = T_aux k (z_aux k t))
    (hz_init : z 0 ∈ leaveOneOutBasin K Ω F)
    (haux_mem : ∀ k : Fin K, ∀ t : ℕ, z_aux k t ∈ leaveOneOutBasin K Ω F)
    (hinit_dist : ∀ k : Fin K, dist (z 0) (z_aux k 0) ≤ ε k 0)
    (hz_omega : ∀ t : ℕ, z t ∈ Ω)
    (hstep_eps : ∀ k : Fin K, ∀ t : ℕ,
      ρ_T * ε k t + dist (T (z_aux k t)) (T_aux k (z_aux k t)) ≤ ε k (t + 1))
    (hstep_F : ∀ k : Fin K, ∀ t : ℕ,
      F k (z_aux k (t + 1)) + ρ_F k * ε k (t + 1) < 1)
    (hρ_F_nonneg : ∀ k : Fin K, 0 ≤ ρ_F k) :
    (∀ t : ℕ, z t ∈ leaveOneOutBasin K Ω F ∧ ∀ k : Fin K, dist (z t) (z_aux k t) ≤ ε k t) ∧
      (∀ z_obj ∈ leaveOneOutBasin K Ω F, T z_obj = z_obj →
        ∀ t : ℕ, dist (z t) z_obj ≤ ρ_T ^ t * dist (z 0) z_obj) := by
  have hind : ∀ t : ℕ,
      z t ∈ leaveOneOutBasin K Ω F ∧ ∀ k : Fin K, dist (z t) (z_aux k t) ≤ ε k t := by
    intro t; induction t with
    | zero => exact ⟨hz_init, hinit_dist⟩
    | succ t ih =>
      obtain ⟨hz_t, hdist_t⟩ := ih
      have hdist_succ (k : Fin K) : dist (z (t + 1)) (z_aux k (t + 1)) ≤ ε k (t + 1) := by
        rw [hz_step t, hz_aux_step k t]
        have h1 := hT_lip (z t) hz_t (z_aux k t) (haux_mem k t)
        have h2 := mul_le_mul_of_nonneg_left (hdist_t k) hρ_T
        linarith [dist_triangle (T (z t)) (T (z_aux k t)) (T_aux k (z_aux k t)), hstep_eps k t]
      have hF_succ (k : Fin K) : F k (z (t + 1)) < 1 := by
        have hlip := hF_lip k (z (t + 1)) (z_aux k (t + 1)) (hz_omega (t + 1)) (haux_mem k (t + 1))
        have hsub : F k (z (t + 1)) - F k (z_aux k (t + 1)) ≤
            ρ_F k * dist (z (t + 1)) (z_aux k (t + 1)) := (le_abs_self _).trans hlip
        have hmul := mul_le_mul_of_nonneg_left (hdist_succ k) (hρ_F_nonneg k)
        linarith [hstep_F k t]
      exact ⟨⟨hz_omega (t + 1), hF_succ⟩, hdist_succ⟩
  refine ⟨hind, ?_⟩
  intro z_obj hz_obj hfix t; induction t with
  | zero => simp
  | succ t ih =>
    calc dist (z (t + 1)) z_obj = dist (T (z t)) (T z_obj) := by rw [hz_step t, hfix]
      _ ≤ ρ_T * dist (z t) z_obj := hT_lip (z t) (hind t).1 z_obj hz_obj
      _ ≤ ρ_T * (ρ_T ^ t * dist (z 0) z_obj) := mul_le_mul_of_nonneg_left ih hρ_T
      _ = ρ_T ^ (t + 1) * dist (z 0) z_obj := by rw [pow_succ', mul_assoc]

/-- On a complete metric space $E$, when $0 \le \rho_T < 1$ and iterates stay in
`leaveOneOutBasin K Ω F`, $(z(t))$ is Cauchy, converges in $E$, and converges geometrically to
any fixed point of $T$ in the basin. -/
theorem leaveOneOut_cauchySeq_tendsto {E : Type*} [MetricSpace E] [CompleteSpace E] {K : ℕ}
    {Ω : Set E} {T : E → E} {F : Fin K → E → ℝ}
    {ρ_T : ℝ} (hρ_T_nonneg : 0 ≤ ρ_T) (hρ_T_lt : ρ_T < 1)
    (hT_lip : ∀ x ∈ leaveOneOutBasin K Ω F, ∀ y ∈ leaveOneOutBasin K Ω F,
      dist (T x) (T y) ≤ ρ_T * dist x y)
    {z : ℕ → E} (hz_step : ∀ t : ℕ, z (t + 1) = T (z t))
    (hz_basin : ∀ t : ℕ, z t ∈ leaveOneOutBasin K Ω F) :
    (∃ z_lim : E, Tendsto z atTop (𝓝 z_lim)) ∧
      (∀ z_obj ∈ leaveOneOutBasin K Ω F, T z_obj = z_obj → Tendsto z atTop (𝓝 z_obj)) := by
  have hstep_le (t : ℕ) : dist (z t) (z (t + 1)) ≤ dist (z 0) (z 1) * ρ_T ^ t := by
    induction t with
    | zero => simp
    | succ t ih =>
      have hsucc1 : z (t + 1) = T (z t) := hz_step t
      have hsucc2 : z (t + 1 + 1) = T (z (t + 1)) := hz_step (t + 1)
      rw [hsucc1, hsucc2]
      calc dist (T (z t)) (T (z (t + 1)))
          ≤ ρ_T * dist (z t) (z (t + 1)) :=
            hT_lip (z t) (hz_basin t) (z (t + 1)) (hz_basin (t + 1))
        _ ≤ ρ_T * (dist (z 0) (z 1) * ρ_T ^ t) := mul_le_mul_of_nonneg_left ih hρ_T_nonneg
        _ = dist (z 0) (z 1) * ρ_T ^ (t + 1) := by rw [pow_succ']; ring
  have hcauchy : CauchySeq z := cauchySeq_of_le_geometric ρ_T (dist (z 0) (z 1)) hρ_T_lt hstep_le
  refine ⟨cauchySeq_tendsto_of_complete hcauchy, ?_⟩
  intro z_obj hz_obj hfix
  have hdist (t : ℕ) : dist (z t) z_obj ≤ ρ_T ^ t * dist (z 0) z_obj := by
    induction t with
    | zero => simp
    | succ t ih =>
      calc dist (z (t + 1)) z_obj = dist (T (z t)) (T z_obj) := by rw [hz_step t, hfix]
        _ ≤ ρ_T * dist (z t) z_obj := hT_lip (z t) (hz_basin t) z_obj hz_obj
        _ ≤ ρ_T * (ρ_T ^ t * dist (z 0) z_obj) := mul_le_mul_of_nonneg_left ih hρ_T_nonneg
        _ = ρ_T ^ (t + 1) * dist (z 0) z_obj := by rw [pow_succ', mul_assoc]
  have htend0 : Tendsto (fun t : ℕ ↦ ρ_T ^ t * dist (z 0) z_obj) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_T_nonneg hρ_T_lt).mul_const
      (dist (z 0) z_obj)
  rw [tendsto_iff_dist_tendsto_zero]; exact squeeze_zero (fun t ↦ dist_nonneg) hdist htend0

private def r2WitnessMap (z : ℝ × ℝ) : ℝ × ℝ :=
  @ite _ (z ∈ Metric.ball (0 : ℝ × ℝ) 1) (Classical.propDecidable _)
    ((1 / 3 : ℝ) • z) (10, 10)

private def r2WitnessAuxMap (k : Fin 2) (v : ℝ × ℝ) : ℝ × ℝ :=
  if k = 0 then (0, v.2 / 3) else (v.1 / 3, 0)

/-- Concrete nontrivial $\mathbb{R}^2$ witness instantiating `leaveOneOut_contraction` and
`leaveOneOut_cauchySeq_tendsto` with a map $T : \mathbb{R} \times \mathbb{R} \to \mathbb{R} \times
\mathbb{R}$ that is discontinuous outside `Metric.ball 0 1` ($T(z) = (10, 10)$ for
$z \notin B(0, 1)$) yet contracts at rate $1 / 3$ on `leaveOneOutBasin 2 (Metric.ball 0 1) F`
and converges geometrically to `0`. -/
theorem exists_leaveOneOut_r2_witness :
    let Ω : Set (ℝ × ℝ) := Metric.ball 0 1
    let F : Fin 2 → ℝ × ℝ → ℝ := fun k z ↦ if k = 0 then 2 * |z.1| else 2 * |z.2|
    let z₀ : ℝ × ℝ := (1 / 4, 1 / 4)
    ∃ T : ℝ × ℝ → ℝ × ℝ,
      (∀ z ∉ Ω, T z = (10, 10)) ∧
      T 0 = 0 ∧
      (∀ t : ℕ, T^[t] z₀ ∈ leaveOneOutBasin 2 Ω F) ∧
      (∀ t : ℕ, dist (T^[t] z₀) 0 ≤ (1 / 3 : ℝ) ^ t * dist z₀ 0) ∧
      Tendsto (fun t ↦ T^[t] z₀) atTop (𝓝 0) := by
  dsimp only
  let Ω : Set (ℝ × ℝ) := Metric.ball 0 1
  let F : Fin 2 → ℝ × ℝ → ℝ := fun k z ↦ if k = 0 then 2 * |z.1| else 2 * |z.2|
  let T := r2WitnessMap
  let T_aux := r2WitnessAuxMap
  let z₀ : ℝ × ℝ := (1 / 4, 1 / 4)
  let z : ℕ → ℝ × ℝ := fun t ↦ T^[t] z₀
  let z_aux : Fin 2 → ℕ → ℝ × ℝ := fun k t ↦ (T_aux k)^[t] z₀
  let ε : Fin 2 → ℕ → ℝ := fun _ _ ↦ 1 / 4
  have hT_eq {x : ℝ × ℝ} (hx : x ∈ Ω) : T x = (1 / 3 : ℝ) • x := ite_eq_left hx
  have hT_out (x : ℝ × ℝ) (hx : x ∉ Ω) : T x = (10, 10) := ite_eq_right hx
  have hT_lip : ∀ x ∈ leaveOneOutBasin 2 Ω F, ∀ y ∈ leaveOneOutBasin 2 Ω F,
      dist (T x) (T y) ≤ (1 / 3 : ℝ) * dist x y := by
    intro x hx y hy
    rw [hT_eq hx.1, hT_eq hy.1, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (by norm_num)]
  have hF_lip : ∀ k : Fin 2, ∀ x y, x ∈ Ω → y ∈ leaveOneOutBasin 2 Ω F →
      |F k x - F k y| ≤ 2 * dist x y := by
    intro k x y _ _
    by_cases hk : k = 0
    · subst hk
      have h1 : |x.1 - y.1| ≤ dist x y := (le_max_left _ _).trans_eq rfl
      have htri : |F 0 x - F 0 y| = 2 * |(|x.1| - |y.1|)| := by
        dsimp [F]; rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [htri]
      exact mul_le_mul_of_nonneg_left ((abs_abs_sub_abs_le x.1 y.1).trans h1) (by norm_num)
    · have h2 : |x.2 - y.2| ≤ dist x y := (le_max_right _ _).trans_eq rfl
      have htri : |F k x - F k y| = 2 * |(|x.2| - |y.2|)| := by
        simp only [F, hk, ↓reduceIte]
        rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [htri]
      exact mul_le_mul_of_nonneg_left ((abs_abs_sub_abs_le x.2 y.2).trans h2) (by norm_num)
  have hz₀_omega : z₀ ∈ Ω := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]; norm_num [z₀]
  have hz₀_basin : z₀ ∈ leaveOneOutBasin 2 Ω F := ⟨hz₀_omega, fun k ↦ by
    by_cases hk : k = 0 <;> simp [F, hk, z₀] <;> norm_num⟩
  have hTaux_norm (k : Fin 2) (v : ℝ × ℝ) : ‖T_aux k v‖ ≤ (1 / 3 : ℝ) * ‖v‖ := by
    by_cases hk : k = 0
    · subst hk
      change ‖((0 : ℝ), v.2 / 3)‖ ≤ (1 / 3 : ℝ) * ‖v‖
      rw [Prod.norm_def, Prod.norm_def, norm_zero, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_div, show |(3 : ℝ)| = 3 by norm_num]
      have h2 : |v.2| ≤ max |v.1| |v.2| := le_max_right _ _
      exact max_le (mul_nonneg (by norm_num) (le_trans (abs_nonneg v.1) (le_max_left _ _)))
        (by linarith)
    · have hT1 : T_aux k v = (v.1 / 3, 0) := by simp [T_aux, r2WitnessAuxMap, hk]
      rw [hT1, Prod.norm_def, Prod.norm_def, norm_zero, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_div, show |(3 : ℝ)| = 3 by norm_num]
      have h1 : |v.1| ≤ max |v.1| |v.2| := le_max_left _ _
      exact max_le (by linarith)
        (mul_nonneg (by norm_num) (le_trans (abs_nonneg v.1) (le_max_left _ _)))
  have haux_mem (k : Fin 2) (t : ℕ) : z_aux k t ∈ leaveOneOutBasin 2 Ω F := by
    induction t with
    | zero => simpa [z_aux] using hz₀_basin
    | succ t ih =>
      rw [show z_aux k (t + 1) = T_aux k (z_aux k t) from Function.iterate_succ_apply' _ _ _]
      rcases ih with ⟨hω, hF⟩
      have hnorm_t : ‖z_aux k t‖ < 1 := by simpa [Ω, Metric.mem_ball, dist_zero_right] using hω
      have hnorm_succ : ‖T_aux k (z_aux k t)‖ < 1 :=
        (hTaux_norm k (z_aux k t)).trans_lt (by linarith)
      refine ⟨by simpa [Ω, Metric.mem_ball, dist_zero_right] using hnorm_succ, fun j ↦ ?_⟩
      by_cases hk : k = 0 <;> by_cases hj : j = 0
      · simp [F, T_aux, r2WitnessAuxMap, hk, hj]
      · have hF1 : 2 * |(z_aux k t).2| < 1 := by simpa [F, hj] using hF j
        have heq : F j (T_aux k (z_aux k t)) = 2 * (|(z_aux k t).2| / 3) := by
          simp [F, T_aux, r2WitnessAuxMap, hk, hj, abs_div]
        rw [heq]; linarith [abs_nonneg (z_aux k t).2]
      · have hF0 : 2 * |(z_aux k t).1| < 1 := by simpa [F, hj] using hF j
        have heq : F j (T_aux k (z_aux k t)) = 2 * (|(z_aux k t).1| / 3) := by
          simp [F, T_aux, r2WitnessAuxMap, hk, hj, abs_div]
        rw [heq]; linarith [abs_nonneg (z_aux k t).1]
      · simp [F, T_aux, r2WitnessAuxMap, hk, hj]
  have hz_omega (t : ℕ) : z t ∈ Ω := by
    induction t with
    | zero => simpa [z] using hz₀_omega
    | succ t ih =>
      rw [show z (t + 1) = T (z t) from Function.iterate_succ_apply' _ _ _, hT_eq ih]
      have hnorm_t : ‖z t‖ < 1 := by simpa [Ω, Metric.mem_ball, dist_zero_right] using ih
      have hnorm_succ : ‖(1 / 3 : ℝ) • z t‖ < 1 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
      simpa [Ω, Metric.mem_ball, dist_zero_right] using hnorm_succ
  have haux0_1 (t : ℕ) : |(z_aux 0 t).1| ≤ 1 / 4 := by
    cases t with
    | zero => norm_num [z_aux, z₀]
    | succ m =>
      rw [show z_aux 0 (m + 1) = T_aux 0 (z_aux 0 m) from Function.iterate_succ_apply' _ _ _]
      simp [T_aux, r2WitnessAuxMap]
  have haux1_2 {k : Fin 2} (hk : k ≠ 0) (t : ℕ) : |(z_aux k t).2| ≤ 1 / 4 := by
    cases t with
    | zero => norm_num [z_aux, z₀]
    | succ m =>
      rw [show z_aux k (m + 1) = T_aux k (z_aux k m) from Function.iterate_succ_apply' _ _ _]
      simp [T_aux, r2WitnessAuxMap, hk]
  have hstep_eps (k : Fin 2) (t : ℕ) :
      (1 / 3 : ℝ) * ε k t + dist (T (z_aux k t)) (T_aux k (z_aux k t)) ≤ ε k (t + 1) := by
    have hω := (haux_mem k t).1
    have hdiff : dist (T (z_aux k t)) (T_aux k (z_aux k t)) ≤ 1 / 12 := by
      rw [hT_eq hω, dist_eq_norm]
      by_cases hk : k = 0
      · subst hk
        have hsub : (1 / 3 : ℝ) • z_aux 0 t - T_aux 0 (z_aux 0 t) =
            ((1 / 3 : ℝ) * (z_aux 0 t).1, 0) := by
          ext <;> simp [T_aux, r2WitnessAuxMap]; ring
        rw [hsub, Prod.norm_def, norm_zero, Real.norm_eq_abs, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3), max_eq_left (by positivity)]
        linarith [haux0_1 t]
      · have hsub : (1 / 3 : ℝ) • z_aux k t - T_aux k (z_aux k t) =
            (0, (1 / 3 : ℝ) * (z_aux k t).2) := by
          ext <;> simp [T_aux, r2WitnessAuxMap, hk]; ring
        rw [hsub, Prod.norm_def, norm_zero, Real.norm_eq_abs, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3), max_eq_right (by positivity)]
        linarith [haux1_2 hk t]
    dsimp [ε] at hdiff ⊢; linarith
  have hstep_F (k : Fin 2) (t : ℕ) : F k (z_aux k (t + 1)) + 2 * ε k (t + 1) < 1 := by
    rw [show z_aux k (t + 1) = T_aux k (z_aux k t) from Function.iterate_succ_apply' _ _ _]
    have hFk : F k (T_aux k (z_aux k t)) = 0 := by
      by_cases hk : k = 0 <;> simp [F, T_aux, r2WitnessAuxMap, hk]
    rw [hFk, zero_add]; norm_num [ε]
  have hmain := leaveOneOut_contraction (by norm_num : (0 : ℝ) ≤ 1 / 3) hT_lip hF_lip
    (fun t ↦ Function.iterate_succ_apply' T t z₀)
    (fun k t ↦ Function.iterate_succ_apply' (T_aux k) t z₀)
    hz₀_basin haux_mem (fun k ↦ by simp [z, z_aux, ε]) hz_omega hstep_eps hstep_F
    (fun _ ↦ by norm_num)
  have h0_basin : (0 : ℝ × ℝ) ∈ leaveOneOutBasin 2 Ω F :=
    ⟨by simp [Ω], fun k ↦ by by_cases hk : k = 0 <;> simp [F, hk]⟩
  have h0_fix : T 0 = 0 := by rw [hT_eq (by simp [Ω] : (0 : ℝ × ℝ) ∈ Ω), smul_zero]
  have htend := (leaveOneOut_cauchySeq_tendsto (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (by norm_num : (1 / 3 : ℝ) < 1) hT_lip (fun t ↦ Function.iterate_succ_apply' T t z₀)
    (fun t ↦ (hmain.1 t).1)).2 0 h0_basin h0_fix
  exact ⟨T, hT_out, h0_fix, fun t ↦ (hmain.1 t).1, hmain.2 0 h0_basin h0_fix, htend⟩

end GeneralLeaveOneOut

end Optimization
