module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpBallSurvival
public import PaperLib.Probability.JumpDirichletHeatKernel.JumpTentCutoff

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Nash Entropy Continuity and Right Difference-Quotient Inequality

This module establishes the analytical core of the Nash–Fabes–Stroock entropy argument for the
killed Dirichlet heat kernel $p_B(t, x, y)$ on Euclidean balls $B = B(y_0, r) \subset \mathbb{R}^d$:

1. **Semigroup $L^2$-difference formula** (`ProbabilityTheory.integral_sq_sub_slice_eq_ball`):
   expresses $\int_B (p_B(s_1, x_0, z) - p_B(s_2, x_0, z))^2\,\mathrm{d}z$ as a second difference
   of the convex semigroup overlap $q_a(t) = \langle p_B(a, x_0, \cdot), P_t^B p_B(a, x_0, \cdot)
   \rangle_{L^2(B)}$.
2. **Continuity of the regularized Nash entropy** (`ProbabilityTheory.continuousOn_nashEntropy`):
   shows $s \mapsto \int_B (\varphi(z)^2 / M_\varphi) \log(p_B(s, x_0, z) + \eta)\,\mathrm{d}z$
   is continuous on $(0, \infty)$ for every $\eta > 0$.
3. **Right difference-quotient inequality** (`ProbabilityTheory.nashEntropy_diff_quotient_lower`):
   bounds the weighted logarithmic Dirichlet difference integrand from above by
   $(G_\eta(s + h) - G_\eta(s)) / h$, the tent-cutoff Dirichlet form bound, and a quadratic
   semigroup remainder that vanishes as $h \downarrow 0$.
-/

open MeasureTheory Set Filter Topology PaperLib.ProbabilityTheory
open scoped ENNReal

namespace ProbabilityTheory

public section

section NashEntropy

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-! ### 1. Semigroup Identities and Continuity of the Nash Entropy -/

private lemma abs_log_sub_log_le {A B η : ℝ} (hη : 0 < η) (hA : η ≤ A) (hB : η ≤ B) :
    |Real.log A - Real.log B| ≤ η⁻¹ * |A - B| := by
  have hord : ∀ {X Y : ℝ}, η ≤ X → X ≤ Y → Real.log Y - Real.log X ≤ η⁻¹ * (Y - X) := by
    intro X Y hX hXY
    have hX0 : 0 < X := hη.trans_le hX
    have hY0 : 0 < Y := hX0.trans_le hXY
    have h1 : Real.log (Y / X) ≤ Y / X - 1 := Real.log_le_sub_one_of_pos (div_pos hY0 hX0)
    rw [Real.log_div hY0.ne' hX0.ne'] at h1
    have h2 : Y / X - 1 = (Y - X) / X := by field_simp [hX0.ne']
    have h3 : (Y - X) / X ≤ η⁻¹ * (Y - X) := by
      rw [← div_eq_inv_mul]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hXY) hη hX
    linarith
  rcases le_total A B with hAB | hBA
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log (hη.trans_le hA) hAB)), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr hAB), neg_sub]
    exact hord hA hAB
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (hη.trans_le hB) hBA)),
      abs_of_nonneg (sub_nonneg.mpr hBA)]
    exact hord hB hBA

/-- Every positive-time spatial slice $z \mapsto p_{B(y_0, r)}(s, x_0, z)$ of the killed ball heat
kernel lies in $L^2(B(y_0, r))$. -/
theorem memLp_two_slice_ball (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    (y₀ : EuclideanSpace ℝ (Fin d)) {r s : ℝ} (hs : 0 < s)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun z ↦ pD (Metric.ball y₀ r) s x₀ z) 2 (volume.restrict (Metric.ball y₀ r)) := by
  have hpB := hsys.killedFamily.isSymmetricSubMarkovDensity (Metric.isOpen_ball (x := y₀) (ε := r))
  have hmeas : AEStronglyMeasurable (fun z ↦ pD (Metric.ball y₀ r) s x₀ z)
      (volume.restrict (Metric.ball y₀ r)) :=
    (hpB.measurable_slice hs x₀).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  refine (hpB.integrableOn_mul hs hs x₀ x₀).congr (ae_of_all _ fun z ↦ ?_)
  dsimp only; rw [hpB.symm hs z x₀, sq]

private lemma subMarkovOp_slice_eq_ball (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    (y₀ : EuclideanSpace ℝ (Fin d)) {r a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t)
    (x₀ : EuclideanSpace ℝ (Fin d)) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ Metric.ball y₀ r) :
    subMarkovOp (Metric.ball y₀ r) (pD (Metric.ball y₀ r)) t
        (fun w ↦ pD (Metric.ball y₀ r) a x₀ w) volume z =
      pD (Metric.ball y₀ r) (a + t) x₀ z := by
  have hpB := hsys.killedFamily.isSymmetricSubMarkovDensity (Metric.isOpen_ball (x := y₀) (ε := r))
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [subMarkovOp_of_nonpos _ _ le_rfl, Set.indicator_of_mem hz, add_zero]
  · rw [subMarkovOp_of_pos _ _ ht_pos, hpB.chapmanKolmogorov ha ht_pos x₀ z]
    refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun w _ ↦ ?_
    rw [hpB.symm ht_pos z w, mul_comm]

/-- $L^2$-difference formula for killed ball heat-kernel slices in terms of the semigroup overlap
function $q(t) = \langle p_B(a, x_0, \cdot), P_t^B p_B(a, x_0, \cdot) \rangle_{L^2(B)}$. -/
theorem integral_sq_sub_slice_eq_ball (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    (y₀ : EuclideanSpace ℝ (Fin d)) {r a s₁ s₂ : ℝ} (ha : 0 < a) (hs₁ : a ≤ s₁) (hs₂ : a ≤ s₂)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    let B := Metric.ball y₀ r
    let q : ℝ → ℝ := fun t ↦ ∫ z in B, pD B a x₀ z *
      subMarkovOp B (pD B) t (fun w ↦ pD B a x₀ w) volume z
    ∫ z in B, (pD B s₁ x₀ z - pD B s₂ x₀ z) ^ 2 =
      q (2 * (s₁ - a)) - 2 * q (s₁ + s₂ - 2 * a) + q (2 * (s₂ - a)) := by
  intro B q
  have hpB := hsys.killedFamily.isSymmetricSubMarkovDensity (Metric.isOpen_ball (x := y₀) (ε := r))
  have hs₁_pos : 0 < s₁ := ha.trans_le hs₁
  have hs₂_pos : 0 < s₂ := ha.trans_le hs₂
  have hmul : ∀ {t₁ t₂ : ℝ}, 0 < t₁ → 0 < t₂ →
      ∫ z in B, pD B t₁ x₀ z * pD B t₂ x₀ z = pD B (t₁ + t₂) x₀ x₀ := by
    intro t₁ t₂ ht₁ ht₂
    rw [hpB.chapmanKolmogorov ht₁ ht₂ x₀ x₀]
    refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ ↦ ?_
    rw [hpB.symm ht₂ z x₀]
  have hq_eq : ∀ {t : ℝ}, 0 ≤ t → q t = pD B (2 * a + t) x₀ x₀ := fun {t} ht ↦ by
    dsimp only [q]
    have hcongr : ∫ z in B, pD B a x₀ z * subMarkovOp B (pD B) t (fun w ↦ pD B a x₀ w) volume z =
        ∫ z in B, pD B a x₀ z * pD B (a + t) x₀ z :=
      setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z hz ↦ by
        rw [subMarkovOp_slice_eq_ball hsys y₀ ha ht x₀ hz]
    rw [hcongr, hmul ha (by linarith : 0 < a + t)]
    congr 1; ring
  have hu₁ := memLp_two_slice_ball hsys y₀ (r := r) hs₁_pos x₀
  have hu₂ := memLp_two_slice_ball hsys y₀ (r := r) hs₂_pos x₀
  have h11 : IntegrableOn (fun z ↦ pD B s₁ x₀ z * pD B s₁ x₀ z) B volume := hu₁.integrable_mul hu₁
  have h12 : IntegrableOn (fun z ↦ pD B s₁ x₀ z * pD B s₂ x₀ z) B volume := hu₁.integrable_mul hu₂
  have h22 : IntegrableOn (fun z ↦ pD B s₂ x₀ z * pD B s₂ x₀ z) B volume := hu₂.integrable_mul hu₂
  have h12_2 : IntegrableOn (fun z ↦ 2 * (pD B s₁ x₀ z * pD B s₂ x₀ z)) B volume :=
    h12.const_mul 2
  have hsub12 : IntegrableOn (fun z ↦
      pD B s₁ x₀ z * pD B s₁ x₀ z - 2 * (pD B s₁ x₀ z * pD B s₂ x₀ z)) B volume :=
    h11.sub h12_2
  have hexp : (fun z ↦ (pD B s₁ x₀ z - pD B s₂ x₀ z) ^ 2) =
      fun z ↦ (pD B s₁ x₀ z * pD B s₁ x₀ z - 2 * (pD B s₁ x₀ z * pD B s₂ x₀ z)) +
        pD B s₂ x₀ z * pD B s₂ x₀ z := by ext z; ring
  rw [hexp, integral_add hsub12 h22, integral_sub h11 h12_2,
    integral_const_mul, hmul hs₁_pos hs₁_pos, hmul hs₁_pos hs₂_pos, hmul hs₂_pos hs₂_pos,
    hq_eq (by linarith : 0 ≤ 2 * (s₁ - a)), hq_eq (by linarith : 0 ≤ s₁ + s₂ - 2 * a),
    hq_eq (by linarith : 0 ≤ 2 * (s₂ - a))]
  have ha1 : 2 * a + 2 * (s₁ - a) = s₁ + s₁ := by ring
  have ha2 : 2 * a + (s₁ + s₂ - 2 * a) = s₁ + s₂ := by ring
  have ha3 : 2 * a + 2 * (s₂ - a) = s₂ + s₂ := by ring
  rw [ha1, ha2, ha3]

/-- Integrability of the regularized Nash entropy integrand
$z \mapsto (\varphi_{y_0, r}(z)^2 / M_\varphi) \log(p_{B(y_0, r)}(s, x_0, z) + \eta)$ on
$B(y_0, r)$. -/
theorem integrableOn_rho_mul_log_slice (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    (y₀ : EuclideanSpace ℝ (Fin d)) {r s η : ℝ} (hr : 0 < r) (hs : 0 < s) (hη : 0 < η)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    let B := Metric.ball y₀ r
    let φ := tentCutoff y₀ r
    let M_φ := ∫ x in B, φ x ^ 2
    IntegrableOn (fun z ↦ (φ z ^ 2 / M_φ) * Real.log (pD B s x₀ z + η)) B volume := by
  intro B φ M_φ
  have hpB := hsys.killedFamily.isSymmetricSubMarkovDensity (Metric.isOpen_ball (x := y₀) (ε := r))
  obtain ⟨C₀, hC₀, hle⟩ := exists_dirichletHeatKernel_le_scaleInv hsys
  have hMφ_pos : 0 < M_φ := by
    dsimp only [M_φ]; rw [integral_tentCutoff_sq_ball y₀ hr]
    exact mul_pos (tentCutoffMass_pos d) (pow_pos hr d)
  have hBfin : volume B < ⊤ := Metric.isBounded_ball.measure_lt_top
  let Umax : ℝ := C₀ * stableLikeScaleInv β α s ^ (-(d : ℝ)) + η
  have hUmax_pos : 0 < Umax := by
    dsimp only [Umax]
    have := stableLikeScaleInv_pos β α hs
    positivity
  let K : ℝ := M_φ⁻¹ * max |Real.log η| |Real.log Umax|
  have hmeas : Measurable (fun z ↦ (φ z ^ 2 / M_φ) * Real.log (pD B s x₀ z + η)) :=
    ((((lipschitzWith_tentCutoff y₀ hr).continuous.measurable.pow_const 2).div_const M_φ).mul
      (Real.measurable_log.comp ((hpB.measurable_slice hs x₀).add measurable_const)))
  refine (integrableOn_const hBfin.ne (C := K)).mono' hmeas.aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  have hφ_le1 : φ z ^ 2 ≤ 1 := by
    have h1 := tentCutoff_le_one y₀ hr z
    have h0 := tentCutoff_nonneg y₀ r z
    nlinarith
  have hρ_nn : 0 ≤ φ z ^ 2 / M_φ := div_nonneg (sq_nonneg _) hMφ_pos.le
  have hρ_le : φ z ^ 2 / M_φ ≤ M_φ⁻¹ := by
    rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (inv_nonneg.mpr hMφ_pos.le) hφ_le1
  have hU_lo : η ≤ pD B s x₀ z + η := le_add_of_nonneg_left (hpB.nonneg hs x₀ z)
  have hU_hi : pD B s x₀ z + η ≤ Umax :=
    add_le_add (hle B Metric.isOpen_ball s hs x₀ z) le_rfl
  have hlog_bd : |Real.log (pD B s x₀ z + η)| ≤ max |Real.log η| |Real.log Umax| := by
    rw [abs_le]
    have h1 : Real.log η ≤ Real.log (pD B s x₀ z + η) := Real.log_le_log hη hU_lo
    have h2 : Real.log (pD B s x₀ z + η) ≤ Real.log Umax :=
      Real.log_le_log (hη.trans_le hU_lo) hU_hi
    refine ⟨?_, ?_⟩
    · linarith [neg_abs_le (Real.log η), le_max_left |Real.log η| |Real.log Umax|]
    · linarith [le_abs_self (Real.log Umax), le_max_right |Real.log η| |Real.log Umax|]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hρ_nn]
  exact mul_le_mul hρ_le hlog_bd (abs_nonneg _) (inv_nonneg.mpr hMφ_pos.le)

/-- Continuity of the regularized Nash entropy
$s \mapsto \int_{B(y_0, r)} (\varphi_{y_0, r}(z)^2 / M_\varphi) \log(p_B(s, x_0, z) + \eta)\,
\mathrm{d}z$ on $(0, \infty)$. -/
theorem continuousOn_nashEntropy (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    (y₀ : EuclideanSpace ℝ (Fin d)) {r η : ℝ} (hr : 0 < r) (hη : 0 < η)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    let B := Metric.ball y₀ r
    let φ := tentCutoff y₀ r
    let M_φ := ∫ x in B, φ x ^ 2
    ContinuousOn (fun s : ℝ ↦ ∫ z in B, (φ z ^ 2 / M_φ) * Real.log (pD B s x₀ z + η)) (Ioi 0) := by
  intro B φ M_φ s₀ (hs₀ : 0 < s₀)
  have hB : IsOpen B := Metric.isOpen_ball
  have hpB := hsys.killedFamily.isSymmetricSubMarkovDensity hB
  have hMφ_pos : 0 < M_φ := by
    dsimp only [M_φ]; rw [integral_tentCutoff_sq_ball y₀ hr]
    exact mul_pos (tentCutoffMass_pos d) (pow_pos hr d)
  have hBfin : volume B < ⊤ := Metric.isBounded_ball.measure_lt_top
  have hfin : IsFiniteMeasure (volume.restrict B) := ⟨by simp [hBfin]⟩
  let a : ℝ := s₀ / 2
  have ha : 0 < a := half_pos hs₀
  let q : ℝ → ℝ := fun t ↦ ∫ z in B, pD B a x₀ z *
    subMarkovOp B (pD B) t (fun w ↦ pD B a x₀ w) volume z
  have hu_a : MemLp (fun w ↦ pD B a x₀ w) 2 (volume.restrict B) :=
    memLp_two_slice_ball hsys y₀ ha x₀
  have hq_cont : ContinuousOn q (Ici 0) :=
    hsys.continuousOn_integral_mul_subMarkovOp_left hB hu_a hu_a
  let G : ℝ → ℝ := fun s ↦ ∫ z in B, (φ z ^ 2 / M_φ) * Real.log (pD B s x₀ z + η)
  let R : ℝ → ℝ := fun s ↦
    (M_φ⁻¹ * η⁻¹ * Real.sqrt (volume.real B)) *
      Real.sqrt (q (2 * (s - a)) - 2 * q (s + s₀ - 2 * a) + q (2 * (s₀ - a)))
  have hR_lim : Tendsto R (nhdsWithin s₀ (Ioi 0)) (nhds 0) := by
    have h2s0 : 0 < 2 * (s₀ - a) := by dsimp only [a]; linarith
    have hq_at : ContinuousAt q (2 * (s₀ - a)) :=
      hq_cont.continuousAt (Ici_mem_nhds h2s0)
    have h1 : Tendsto (fun s ↦ q (2 * (s - a))) (nhdsWithin s₀ (Ioi 0))
        (nhds (q (2 * (s₀ - a)))) :=
      hq_at.tendsto.comp
        (((continuous_id.sub continuous_const).const_mul 2).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds)
    have h2 : Tendsto (fun s ↦ q (s + s₀ - 2 * a)) (nhdsWithin s₀ (Ioi 0))
        (nhds (q (2 * (s₀ - a)))) := by
      have harg : Tendsto (fun s ↦ s + s₀ - 2 * a) (nhdsWithin s₀ (Ioi 0))
          (nhds (2 * (s₀ - a))) := by
        have : s₀ + s₀ - 2 * a = 2 * (s₀ - a) := by ring
        rw [← this]
        exact (((continuous_id.add continuous_const).sub
          continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      exact hq_at.tendsto.comp harg
    have hdiff : Tendsto (fun s ↦ q (2 * (s - a)) - 2 * q (s + s₀ - 2 * a) + q (2 * (s₀ - a)))
        (nhdsWithin s₀ (Ioi 0)) (nhds 0) := by
      have h0 : q (2 * (s₀ - a)) - 2 * q (2 * (s₀ - a)) + q (2 * (s₀ - a)) = 0 := by ring
      simpa only [h0] using (h1.sub (h2.const_mul 2)).add
        (tendsto_const_nhds (x := q (2 * (s₀ - a))))
    have hsqrt : Tendsto (fun s ↦
        Real.sqrt (q (2 * (s - a)) - 2 * q (s + s₀ - 2 * a) + q (2 * (s₀ - a))))
        (nhdsWithin s₀ (Ioi 0)) (nhds 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hdiff
    simpa only [mul_zero] using hsqrt.const_mul (M_φ⁻¹ * η⁻¹ * Real.sqrt (volume.real B))
  have hbound : ∀ᶠ s in nhdsWithin s₀ (Ioi 0), ‖G s - G s₀‖ ≤ R s := by
    have hev : ∀ᶠ s in nhdsWithin s₀ (Ioi 0), a < s :=
      nhdsWithin_le_nhds (Ioi_mem_nhds (by dsimp only [a]; linarith))
    filter_upwards [hev] with s hs_gt
    have hs : 0 < s := ha.trans hs_gt
    have hint_s := integrableOn_rho_mul_log_slice hsys y₀ hr hs hη x₀
    have hint_s0 := integrableOn_rho_mul_log_slice hsys y₀ hr hs₀ hη x₀
    have hG_diff : G s - G s₀ = ∫ z in B,
        (φ z ^ 2 / M_φ) * (Real.log (pD B s x₀ z + η) - Real.log (pD B s₀ x₀ z + η)) := by
      dsimp only [G]
      rw [← integral_sub hint_s hint_s0]
      refine setIntegral_congr_fun hB.measurableSet fun z _ ↦ by ring
    have hsub_memLp : MemLp (fun z ↦ |pD B s x₀ z - pD B s₀ x₀ z|) 2 (volume.restrict B) :=
      ((memLp_two_slice_ball hsys y₀ hs x₀).sub (memLp_two_slice_ball hsys y₀ hs₀ x₀)).abs
    have habs_int : IntegrableOn (fun z ↦ |pD B s x₀ z - pD B s₀ x₀ z|) B volume :=
      hsub_memLp.integrable one_le_two
    have hnorm_le : |G s - G s₀| ≤ (M_φ⁻¹ * η⁻¹) * ∫ z in B, |pD B s x₀ z - pD B s₀ x₀ z| := by
      rw [hG_diff, ← integral_const_mul]
      refine (abs_integral_le_integral_abs).trans ?_
      have hdiff_int : IntegrableOn (fun z ↦
          |φ z ^ 2 / M_φ * (Real.log (pD B s x₀ z + η) - Real.log (pD B s₀ x₀ z + η))|)
          B volume :=
        (hint_s.sub hint_s0).norm.congr (ae_of_all _ fun z ↦ by
          dsimp only; rw [Pi.sub_apply, Real.norm_eq_abs]; congr 1
          dsimp only [B, φ, M_φ]; ring)
      refine setIntegral_mono_on hdiff_int (habs_int.const_mul _)
        hB.measurableSet fun z _ ↦ ?_
      have hφ_le1 : φ z ^ 2 ≤ 1 := by
        have h1 := tentCutoff_le_one y₀ hr z
        have h0 := tentCutoff_nonneg y₀ r z
        nlinarith
      have hρ_nn : 0 ≤ φ z ^ 2 / M_φ := div_nonneg (sq_nonneg _) hMφ_pos.le
      have hρ_le : φ z ^ 2 / M_φ ≤ M_φ⁻¹ := by
        rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (inv_nonneg.mpr hMφ_pos.le) hφ_le1
      have hlog := abs_log_sub_log_le hη (le_add_of_nonneg_left (hpB.nonneg hs x₀ z))
        (le_add_of_nonneg_left (hpB.nonneg hs₀ x₀ z))
      have hsub_eq : (pD B s x₀ z + η) - (pD B s₀ x₀ z + η) = pD B s x₀ z - pD B s₀ x₀ z := by ring
      rw [hsub_eq] at hlog
      rw [abs_mul, abs_of_nonneg hρ_nn, mul_assoc]
      exact mul_le_mul hρ_le hlog (abs_nonneg _) (inv_nonneg.mpr hMφ_pos.le)
    have hcs_sq : (∫ z in B, |pD B s x₀ z - pD B s₀ x₀ z|) ^ 2 ≤
        volume.real B * ∫ z in B, (pD B s x₀ z - pD B s₀ x₀ z) ^ 2 := by
      have h1 := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
        (memLp_const (1 : ℝ)) hsub_memLp
      simp only [one_mul, one_pow, setIntegral_const, smul_eq_mul, mul_one, sq_abs] at h1
      exact h1
    have hcs : ∫ z in B, |pD B s x₀ z - pD B s₀ x₀ z| ≤
        Real.sqrt (volume.real B) * Real.sqrt (∫ z in B, (pD B s x₀ z - pD B s₀ x₀ z) ^ 2) := by
      rw [← Real.sqrt_mul measureReal_nonneg]
      exact (Real.sqrt_sq (integral_nonneg fun z ↦ abs_nonneg _)).symm.trans_le
        (Real.sqrt_le_sqrt hcs_sq)
    have hsq_eq := integral_sq_sub_slice_eq_ball hsys y₀ (r := r) ha hs_gt.le
      (show a ≤ s₀ by dsimp only [a]; linarith) x₀
    rw [Real.norm_eq_abs]
    calc |G s - G s₀|
        ≤ (M_φ⁻¹ * η⁻¹) * ∫ z in B, |pD B s x₀ z - pD B s₀ x₀ z| := hnorm_le
      _ ≤ (M_φ⁻¹ * η⁻¹) * (Real.sqrt (volume.real B) *
            Real.sqrt (∫ z in B, (pD B s x₀ z - pD B s₀ x₀ z) ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = R s := by dsimp only [R]; rw [hsq_eq]; ring
  have hlim0 : Tendsto (fun s ↦ G s - G s₀) (nhdsWithin s₀ (Ioi 0)) (nhds 0) :=
    squeeze_zero_norm' hbound hR_lim
  have hlim : Tendsto G (nhdsWithin s₀ (Ioi 0)) (nhds (G s₀)) := by
    have := hlim0.add tendsto_const_nhds (b := G s₀)
    simpa only [sub_add_cancel, zero_add] using this
  exact hlim

/-! ### 2. Right Difference-Quotient Bound for the Nash Entropy -/

/-- Right difference-quotient inequality for the regularized Nash entropy $G_\eta(s)$, upper
bounding the weighted logarithmic jump-energy integrand by $(G_\eta(s + h) - G_\eta(s))/h$, the
scale-normalized tent-cutoff Dirichlet energy, and the quadratic $L^2$-difference remainder. -/
theorem nashEntropy_diff_quotient_lower (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {C_E : ℝ}
    (hE : ∀ r > 0, ∀ y₀ : EuclideanSpace ℝ (Fin d),
      nonlocalEuclideanDirichletForm β α ψ κ Set.univ (tentCutoff y₀ r) (tentCutoff y₀ r) ≤
        C_E * r ^ d / stableLikeScale β α r)
    (y₀ : EuclideanSpace ℝ (Fin d)) {r s h η : ℝ} (hr : 0 < r) (hs : 0 < s) (hh : 0 < h)
    (hη : 0 < η) (x₀ : EuclideanSpace ℝ (Fin d)) :
    let B := Metric.ball y₀ r
    let φ := tentCutoff y₀ r
    let M_φ := ∫ x in B, φ x ^ 2
    let u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t z ↦ pD B t x₀ z
    let U : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t z ↦ u t z + η
    let G : ℝ → ℝ := fun t ↦ ∫ z in B, (φ z ^ 2 / M_φ) * Real.log (U t z)
    ENNReal.ofReal (4 * M_φ)⁻¹ *
        ∫⁻ q in B ×ˢ B,
          ENNReal.ofReal (h⁻¹ * (min (φ q.1) (φ q.2) ^ 2 *
            (Real.log (U s q.1) - Real.log (U s q.2)) ^ 2) * pD B h q.1 q.2)
          ∂(volume.prod volume) ≤
      ENNReal.ofReal ((G (s + h) - G s) / h +
        C_E / tentCutoffMass d / stableLikeScale β α r +
        M_φ⁻¹ * η⁻¹ ^ 2 * h⁻¹ * ∫ z in B, (u (s + h) z - u s z) ^ 2) := by
  intro B φ M_φ u U G
  have hB : IsOpen B := Metric.isOpen_ball
  have hBm : MeasurableSet B := hB.measurableSet
  have hBfin : volume B < ⊤ := Metric.isBounded_ball.measure_lt_top
  have hfin : IsFiniteMeasure (volume.restrict B) := ⟨by simp [hBfin]⟩
  have hpB := hsys.killedFamily.isSymmetricSubMarkovDensity hB
  have hCφ : 0 < tentCutoffMass d := tentCutoffMass_pos d
  have hMφ_eq : M_φ = tentCutoffMass d * r ^ d := integral_tentCutoff_sq_ball y₀ hr
  have hMφ_pos : 0 < M_φ := by rw [hMφ_eq]; positivity
  have hΦ_pos : 0 < stableLikeScale β α r := stableLikeScale_pos β α hr
  have hφ_cont : Continuous φ := (lipschitzWith_tentCutoff y₀ hr).continuous
  have hφ_meas : Measurable φ := hφ_cont.measurable
  have hφ_memLp : MemLp φ 2 (volume.restrict B) :=
    (hφ_cont.memLp_of_hasCompactSupport (hasCompactSupport_tentCutoff y₀ hr) :
      MemLp φ 2 volume).restrict B
  have hu_s_meas : Measurable (u s) := hpB.measurable_slice hs x₀
  have hu_sh_meas : Measurable (u (s + h)) := hpB.measurable_slice (add_pos hs hh) x₀
  have hU_s_meas : Measurable (U s) := hu_s_meas.add measurable_const
  obtain ⟨C₀, hC₀, hle⟩ := exists_dirichletHeatKernel_le_scaleInv hsys
  let M_u : ℝ := C₀ * stableLikeScaleInv β α s ^ (-(d : ℝ)) + η
  have hMu_pos : 0 < M_u := by
    dsimp only [M_u]; have := stableLikeScaleInv_pos β α hs; positivity
  have hU_lo : ∀ z, η ≤ U s z := fun z ↦ le_add_of_nonneg_left (hpB.nonneg hs x₀ z)
  have hU_hi : ∀ z, U s z ≤ M_u := fun z ↦ add_le_add (hle B hB s hs x₀ z) le_rfl
  have hφ_bd : ∀ z, 0 ≤ φ z ∧ φ z ≤ 1 := fun z ↦
    ⟨tentCutoff_nonneg y₀ r z, tentCutoff_le_one y₀ hr z⟩
  have hφ2_le : ∀ z, φ z ^ 2 ≤ 1 := fun z ↦ by have := hφ_bd z; nlinarith
  -- Step A: Apply log_sub_log_ge_sub_div_sub_sq to G(s + h) - G(s)
  let I : ℝ := ∫ x in B, (φ x ^ 2 / U s x) * (u (s + h) x - u s x)
  have hu_s_memLp := memLp_two_slice_ball hsys y₀ (r := r) hs x₀
  have hu_sh_memLp := memLp_two_slice_ball hsys y₀ (r := r) (add_pos hs hh) x₀
  have hsq_int : IntegrableOn (fun z ↦ (u (s + h) z - u s z) ^ 2) B volume :=
    (memLp_two_iff_integrable_sq (hu_sh_memLp.sub hu_s_memLp).aestronglyMeasurable).mp
      (hu_sh_memLp.sub hu_s_memLp)
  have hI_int : IntegrableOn (fun x ↦ (φ x ^ 2 / U s x) * (u (s + h) x - u s x)) B volume := by
    have hdiff_int : IntegrableOn (fun x ↦ u (s + h) x - u s x) B volume :=
      (hu_sh_memLp.sub hu_s_memLp).integrable one_le_two
    refine (hdiff_int.norm.const_mul η⁻¹).mono'
      ((((hφ_meas.pow_const 2).div hU_s_meas).mul (hu_sh_meas.sub hu_s_meas)).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (div_nonneg (sq_nonneg _) (hη.trans_le (hU_lo x)).le)]
    have h1 : φ x ^ 2 / U s x ≤ η⁻¹ := by
      rw [div_le_iff₀ (hη.trans_le (hU_lo x))]
      calc φ x ^ 2 ≤ 1 := hφ2_le x
        _ = η⁻¹ * η := (inv_mul_cancel₀ hη.ne').symm
        _ ≤ η⁻¹ * U s x := mul_le_mul_of_nonneg_left (hU_lo x) (inv_nonneg.mpr hη.le)
    rw [Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  have hG_step1 : M_φ⁻¹ * I - M_φ⁻¹ * η⁻¹ ^ 2 * ∫ z in B, (u (s + h) z - u s z) ^ 2 ≤
      G (s + h) - G s := by
    have hint_sh := integrableOn_rho_mul_log_slice hsys y₀ hr (add_pos hs hh) hη x₀
    have hint_s := integrableOn_rho_mul_log_slice hsys y₀ hr hs hη x₀
    have hG_diff : G (s + h) - G s = ∫ x in B,
        (φ x ^ 2 / M_φ) * (Real.log (U (s + h) x) - Real.log (U s x)) := by
      dsimp only [G]
      rw [← integral_sub hint_sh hint_s]
      refine setIntegral_congr_fun hBm fun x _ ↦ by ring
    have hpt : ∀ x ∈ B,
        M_φ⁻¹ * ((φ x ^ 2 / U s x) * (u (s + h) x - u s x)) -
          M_φ⁻¹ * η⁻¹ ^ 2 * (u (s + h) x - u s x) ^ 2 ≤
        (φ x ^ 2 / M_φ) * (Real.log (U (s + h) x) - Real.log (U s x)) := fun x _ ↦ by
      have hlog := log_sub_log_ge_sub_div_sub_sq hη
        (le_add_of_nonneg_left (hpB.nonneg (add_pos hs hh) x₀ x)) (hU_lo x)
      have hsub : U (s + h) x - U s x = u (s + h) x - u s x := by dsimp only [U]; ring
      rw [hsub] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (div_nonneg (sq_nonneg (φ x)) hMφ_pos.le)
      have hrem : (φ x ^ 2 / M_φ) * ((u (s + h) x - u s x) ^ 2 / η ^ 2) ≤
          M_φ⁻¹ * η⁻¹ ^ 2 * (u (s + h) x - u s x) ^ 2 := by
        have h1 : (φ x ^ 2 / M_φ) * ((u (s + h) x - u s x) ^ 2 / η ^ 2) =
            φ x ^ 2 * (M_φ⁻¹ * η⁻¹ ^ 2 * (u (s + h) x - u s x) ^ 2) := by
          rw [inv_pow]; ring
        rw [h1]
        exact mul_le_of_le_one_left (by positivity) (hφ2_le x)
      have hlhs : (φ x ^ 2 / M_φ) * ((u (s + h) x - u s x) / U s x) =
          M_φ⁻¹ * ((φ x ^ 2 / U s x) * (u (s + h) x - u s x)) := by ring
      linarith
    rw [hG_diff, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hI_int.const_mul M_φ⁻¹) (hsq_int.const_mul (M_φ⁻¹ * η⁻¹ ^ 2))]
    exact setIntegral_mono_on ((hI_int.const_mul _).sub (hsq_int.const_mul _))
      ((hint_sh.sub hint_s).congr (ae_of_all _ fun x ↦ by
        rw [Pi.sub_apply]; dsimp only [B, φ, M_φ, u, U]; ring)) hBm hpt
  -- Step B: Symmetrize I over B × B
  let μB := volume.restrict B
  let μBB := μB.prod μB
  have hpB_prod_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      pD B h q.1 q.2) μBB := by
    have hm : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        pD B h q.1 q.2) := hpB.measurable_kernel hh
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun x ↦ hpB.integrableOn_slice hh x, ?_⟩
    refine (integrableOn_const hBfin.ne (C := (1 : ℝ))).mono'
      (hm.norm.stronglyMeasurable.integral_prod_right'.measurable.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    have heq : (fun y ↦ ‖pD B h x y‖) = fun y ↦ pD B h x y :=
      funext fun y ↦ Real.norm_of_nonneg (hpB.nonneg hh x y)
    rw [heq, Real.norm_of_nonneg (integral_nonneg fun y ↦ hpB.nonneg hh x y)]
    have h1 := hpB.survivalProb_le_one hh x
    simpa only [survivalProb_apply] using h1
  let K : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q ↦ (φ q.1 ^ 2 / U s q.1) * (U s q.2 - U s q.1) * pD B h q.1 q.2
  have hK_int : Integrable K μBB := by
    have hmK : Measurable K :=
      ((((hφ_meas.comp measurable_fst).pow_const 2).div (hU_s_meas.comp measurable_fst)).mul
        ((hU_s_meas.comp measurable_snd).sub (hU_s_meas.comp measurable_fst))).mul
        (hpB.measurable_kernel hh)
    refine (hpB_prod_int.const_mul (η⁻¹ * (2 * M_u))).mono' hmK.aestronglyMeasurable
      (ae_of_all _ fun q ↦ ?_)
    have h1 : φ q.1 ^ 2 / U s q.1 ≤ η⁻¹ := by
      rw [div_le_iff₀ (hη.trans_le (hU_lo q.1))]
      calc φ q.1 ^ 2 ≤ 1 := hφ2_le q.1
        _ = η⁻¹ * η := (inv_mul_cancel₀ hη.ne').symm
        _ ≤ η⁻¹ * U s q.1 := mul_le_mul_of_nonneg_left (hU_lo q.1) (inv_nonneg.mpr hη.le)
    have h2 : |U s q.2 - U s q.1| ≤ 2 * M_u := by
      have hlo1 := hη.le.trans (hU_lo q.1)
      have hlo2 := hη.le.trans (hU_lo q.2)
      rw [abs_le]; constructor <;> linarith [hU_hi q.1, hU_hi q.2]
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (div_nonneg (sq_nonneg _) (hη.trans_le (hU_lo q.1)).le),
      abs_of_nonneg (hpB.nonneg hh q.1 q.2)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul h1 h2 (abs_nonneg _) (inv_nonneg.mpr hη.le)) (hpB.nonneg hh q.1 q.2)
  have hK_swap_int : Integrable (fun q ↦ K (q.2, q.1)) μBB := hK_int.swap
  have hkill_int : IntegrableOn
      (fun x ↦ (φ x ^ 2 * u s x / U s x) * (1 - survivalProb (pD B) B h x volume)) B volume := by
    have hsurv_m : Measurable (fun x ↦ survivalProb (pD B) B h x volume) := by
      have heq : (fun x ↦ survivalProb (pD B) B h x volume) = fun x ↦ ∫ y in B, pD B h x y :=
        funext fun x ↦ survivalProb_apply (pD B) B h x volume
      rw [heq]; exact (hpB.measurable_kernel hh).stronglyMeasurable.integral_prod_right'.measurable
    have hm : Measurable
        (fun x ↦ (φ x ^ 2 * u s x / U s x) * (1 - survivalProb (pD B) B h x volume)) :=
      (((hφ_meas.pow_const 2).mul hu_s_meas).div hU_s_meas).mul (measurable_const.sub hsurv_m)
    refine (integrableOn_const hBfin.ne (C := (1 : ℝ))).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    have huU : 0 ≤ u s x / U s x ∧ u s x / U s x ≤ 1 := by
      refine ⟨div_nonneg (hpB.nonneg hs x₀ x) (hη.trans_le (hU_lo x)).le,
        (div_le_one (hη.trans_le (hU_lo x))).mpr (by dsimp only [U]; linarith)⟩
    have hS : 0 ≤ 1 - survivalProb (pD B) B h x volume ∧
        1 - survivalProb (pD B) B h x volume ≤ 1 :=
      ⟨sub_nonneg.mpr (hpB.survivalProb_le_one hh x), by linarith [hpB.survivalProb_nonneg hh x]⟩
    have hfac : φ x ^ 2 * u s x / U s x = φ x ^ 2 * (u s x / U s x) := by ring
    rw [Real.norm_eq_abs, hfac, abs_of_nonneg
      (mul_nonneg (mul_nonneg (sq_nonneg _) huU.1) hS.1)]
    calc φ x ^ 2 * (u s x / U s x) * (1 - survivalProb (pD B) B h x volume)
        ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul (hφ2_le x) huU.2 huU.1 zero_le_one) hS.2 hS.1
            (mul_nonneg zero_le_one zero_le_one)
      _ = 1 := by ring
  have hI_symm : I =
      (1 / 2 : ℝ) * ∫ q, (-(φ q.1 ^ 2 / U s q.1 - φ q.2 ^ 2 / U s q.2) * (U s q.1 - U s q.2)) *
          pD B h q.1 q.2 ∂μBB -
        ∫ x in B, (φ x ^ 2 * u s x / U s x) * (1 - survivalProb (pD B) B h x volume) := by
    have hI_split : I = (∫ q, K q ∂μBB) -
        ∫ x in B, (φ x ^ 2 * u s x / U s x) * (1 - survivalProb (pD B) B h x volume) := by
      rw [integral_prod _ hK_int]
      have houter_int : Integrable (fun x ↦ ∫ y in B, K (x, y)) μB := hK_int.integral_prod_left
      rw [← integral_sub houter_int hkill_int]
      refine setIntegral_congr_fun hBm fun x _ ↦ ?_
      have hck : u (s + h) x = ∫ y in B, pD B h x y * u s y := by
        dsimp only [u]
        rw [hpB.chapmanKolmogorov hs hh x₀ x]
        refine setIntegral_congr_fun hBm fun y _ ↦ ?_
        rw [hpB.symm hh y x, mul_comm]
      have hinner_int : IntegrableOn (fun y ↦ pD B h x y * u s y) B volume := by
        refine ((hpB.integrableOn_slice hh x).const_mul M_u).mono'
          ((hpB.measurable_slice hh x).mul hu_s_meas).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (hpB.nonneg hh x y) (hpB.nonneg hs x₀ y)), mul_comm]
        exact mul_le_mul_of_nonneg_right (by linarith [hU_hi y]) (hpB.nonneg hh x y)
      have hinner_eq : ∫ y in B, K (x, y) =
          (φ x ^ 2 / U s x) * (u (s + h) x - u s x * survivalProb (pD B) B h x volume) := by
        have h1 : (fun y ↦ K (x, y)) =
            fun y ↦ (φ x ^ 2 / U s x) * (pD B h x y * u s y - pD B h x y * u s x) := by
          ext y; dsimp only [K, U]; ring
        rw [h1, integral_const_mul,
          integral_sub hinner_int ((hpB.integrableOn_slice hh x).mul_const (u s x)),
          integral_mul_const, ← hck, ← survivalProb_apply, mul_comm (survivalProb _ _ _ _ _)]
      rw [hinner_eq]
      ring
    have hK_eq_swap : ∫ q, K q ∂μBB = ∫ q, K (q.2, q.1) ∂μBB := by
      rw [integral_prod_symm _ hK_int, integral_prod _ hK_swap_int]
    have havg : ∫ q, K q ∂μBB = (1 / 2 : ℝ) * ∫ q, (K q + K (q.2, q.1)) ∂μBB := by
      rw [integral_add hK_int hK_swap_int, ← hK_eq_swap]; ring
    have hsum_eq : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          K q + K (q.2, q.1)) =
        fun q ↦ (-(φ q.1 ^ 2 / U s q.1 - φ q.2 ^ 2 / U s q.2) * (U s q.1 - U s q.2)) *
          pD B h q.1 q.2 := by
      ext ⟨x, y⟩; dsimp only [K]; rw [hpB.symm hh y x]; ring
    rw [hI_split, havg, hsum_eq]
  -- Step C: Combine with 2 * ⟨φ, (I - P_h^B) φ⟩ and pointwise_log_dirichlet_ineq
  have hdir_eq := integral_mul_sub_subMarkovOp_eq hpB hh hφ_memLp
  have hlog_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      min (φ q.1) (φ q.2) ^ 2 * (Real.log (U s q.1) - Real.log (U s q.2)) ^ 2 *
        pD B h q.1 q.2) μBB := by
    have hm : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        min (φ q.1) (φ q.2) ^ 2 * (Real.log (U s q.1) - Real.log (U s q.2)) ^ 2 *
          pD B h q.1 q.2) :=
      ((((hφ_meas.comp measurable_fst).min (hφ_meas.comp measurable_snd)).pow_const 2).mul
        (((Real.measurable_log.comp (hU_s_meas.comp measurable_fst)).sub
          (Real.measurable_log.comp (hU_s_meas.comp measurable_snd))).pow_const 2)).mul
        (hpB.measurable_kernel hh)
    let Lmax : ℝ := 2 * max |Real.log η| |Real.log M_u|
    refine (hpB_prod_int.const_mul (Lmax ^ 2)).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun q ↦ ?_)
    have hmin_le : min (φ q.1) (φ q.2) ^ 2 ≤ 1 := by
      have h1 : 0 ≤ min (φ q.1) (φ q.2) := le_min (hφ_bd q.1).1 (hφ_bd q.2).1
      have h2 : min (φ q.1) (φ q.2) ≤ 1 := (min_le_left _ _).trans (hφ_bd q.1).2
      nlinarith
    have hlog_pt : ∀ z, |Real.log (U s z)| ≤ max |Real.log η| |Real.log M_u| := fun z ↦ by
      rw [abs_le]
      have h1 := Real.log_le_log hη (hU_lo z)
      have h2 := Real.log_le_log (hη.trans_le (hU_lo z)) (hU_hi z)
      exact ⟨by linarith [neg_abs_le (Real.log η), le_max_left |Real.log η| |Real.log M_u|],
        by linarith [le_abs_self (Real.log M_u), le_max_right |Real.log η| |Real.log M_u|]⟩
    have hdiff_sq : (Real.log (U s q.1) - Real.log (U s q.2)) ^ 2 ≤ Lmax ^ 2 := by
      have h1 : |Real.log (U s q.1) - Real.log (U s q.2)| ≤ Lmax := by
        calc |Real.log (U s q.1) - Real.log (U s q.2)|
            ≤ |Real.log (U s q.1)| + |Real.log (U s q.2)| := abs_sub _ _
          _ ≤ Lmax := by dsimp only [Lmax]; linarith [hlog_pt q.1, hlog_pt q.2]
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rwa [sq_abs] at h2
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (hpB.nonneg hh q.1 q.2))]
    have hprod_le : min (φ q.1) (φ q.2) ^ 2 * (Real.log (U s q.1) - Real.log (U s q.2)) ^ 2 ≤
        Lmax ^ 2 :=
      (mul_le_mul hmin_le hdiff_sq (sq_nonneg _) zero_le_one).trans_eq (one_mul _)
    exact mul_le_mul_of_nonneg_right hprod_le (hpB.nonneg hh q.1 q.2)
  have hphi_sq_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (φ q.1 - φ q.2) ^ 2 * pD B h q.1 q.2) μBB := by
    have hm : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (φ q.1 - φ q.2) ^ 2 * pD B h q.1 q.2) :=
      (((hφ_meas.comp measurable_fst).sub (hφ_meas.comp measurable_snd)).pow_const 2).mul
        (hpB.measurable_kernel hh)
    refine (hpB_prod_int.const_mul (4 : ℝ)).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun q ↦ ?_)
    have hdiff : (φ q.1 - φ q.2) ^ 2 ≤ 4 := by
      have h1 := hφ_bd q.1; have h2 := hφ_bd q.2; nlinarith
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hpB.nonneg hh q.1 q.2))]
    exact mul_le_mul_of_nonneg_right hdiff (hpB.nonneg hh q.1 q.2)
  have hcore : (1 / 4 : ℝ) * ∫ q, min (φ q.1) (φ q.2) ^ 2 *
        (Real.log (U s q.1) - Real.log (U s q.2)) ^ 2 * pD B h q.1 q.2 ∂μBB ≤
      I + 2 * ∫ x in B, φ x * (φ x - subMarkovOp B (pD B) h φ volume x) := by
    have hkill_diff_nn : 0 ≤
        2 * (∫ x in B, φ x ^ 2 * (1 - survivalProb (pD B) B h x volume)) -
          ∫ x in B, (φ x ^ 2 * u s x / U s x) * (1 - survivalProb (pD B) B h x volume) := by
      have hφ2kill_int : IntegrableOn
          (fun x ↦ φ x ^ 2 * (1 - survivalProb (pD B) B h x volume)) B volume := by
        have hsurv_m : Measurable (fun x ↦ survivalProb (pD B) B h x volume) := by
          have heq : (fun x ↦ survivalProb (pD B) B h x volume) = fun x ↦ ∫ y in B, pD B h x y :=
            funext fun x ↦ survivalProb_apply (pD B) B h x volume
          rw [heq]
          exact (hpB.measurable_kernel hh).stronglyMeasurable.integral_prod_right'.measurable
        refine (integrableOn_const hBfin.ne (C := (1 : ℝ))).mono'
          (((hφ_meas.pow_const 2).mul (measurable_const.sub hsurv_m)).aestronglyMeasurable)
          (ae_of_all _ fun x ↦ ?_)
        have hS : 0 ≤ 1 - survivalProb (pD B) B h x volume ∧
            1 - survivalProb (pD B) B h x volume ≤ 1 :=
          ⟨sub_nonneg.mpr (hpB.survivalProb_le_one hh x),
            by linarith [hpB.survivalProb_nonneg hh x]⟩
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hS.1)]
        nlinarith [hφ2_le x, sq_nonneg (φ x)]
      rw [← integral_const_mul, ← integral_sub (hφ2kill_int.const_mul 2) hkill_int]
      refine integral_nonneg fun x ↦ ?_
      have hS : 0 ≤ 1 - survivalProb (pD B) B h x volume :=
        sub_nonneg.mpr (hpB.survivalProb_le_one hh x)
      have huU : u s x / U s x ≤ 1 :=
        (div_le_one (hη.trans_le (hU_lo x))).mpr (by dsimp only [U]; linarith)
      have hfac : 2 * (φ x ^ 2 * (1 - survivalProb (pD B) B h x volume)) -
          (φ x ^ 2 * u s x / U s x) * (1 - survivalProb (pD B) B h x volume) =
          φ x ^ 2 * (2 - u s x / U s x) * (1 - survivalProb (pD B) B h x volume) := by ring
      rw [hfac]
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) hS
    have hK_symm_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (-(φ q.1 ^ 2 / U s q.1 - φ q.2 ^ 2 / U s q.2) * (U s q.1 - U s q.2)) *
          pD B h q.1 q.2) μBB := by
      have heq : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (-(φ q.1 ^ 2 / U s q.1 - φ q.2 ^ 2 / U s q.2) * (U s q.1 - U s q.2)) *
              pD B h q.1 q.2) = fun q ↦ K q + K (q.2, q.1) := by
        ext ⟨x, y⟩; dsimp only [K]; rw [hpB.symm hh y x]; ring
      rw [heq]; exact hK_int.add hK_swap_int
    have hpt_pair : (1 / 4 : ℝ) * ∫ q, min (φ q.1) (φ q.2) ^ 2 *
          (Real.log (U s q.1) - Real.log (U s q.2)) ^ 2 * pD B h q.1 q.2 ∂μBB ≤
        (1 / 2 : ℝ) * ∫ q, (-(φ q.1 ^ 2 / U s q.1 - φ q.2 ^ 2 / U s q.2) *
            (U s q.1 - U s q.2)) * pD B h q.1 q.2 ∂μBB +
          ∫ q, (φ q.1 - φ q.2) ^ 2 * pD B h q.1 q.2 ∂μBB := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hK_symm_int.const_mul (1 / 2 : ℝ)) hphi_sq_int]
      refine integral_mono (hlog_int.const_mul (1 / 4 : ℝ))
        ((hK_symm_int.const_mul (1 / 2 : ℝ)).add hphi_sq_int) fun q ↦ ?_
      have hpw := pointwise_log_dirichlet_ineq (hφ_bd q.1).1 (hφ_bd q.2).1
        (hη.trans_le (hU_lo q.1)) (hη.trans_le (hU_lo q.2))
      have hmul := mul_le_mul_of_nonneg_right hpw (hpB.nonneg hh q.1 q.2)
      linarith
    rw [hI_symm, hdir_eq]
    linarith
  -- Step D: Bound 2 * h⁻¹ * ⟨φ, (I - P_h^B) φ⟩ via exists_tentCutoff_dirichletForm_le
  have hsupp : tsupport φ ⊆ B :=
    (tsupport_tentCutoff_subset y₀ hr).trans (Metric.closedBall_subset_ball (by linarith))
  have hdir_ub : 2 * (h⁻¹ * ∫ x in B, φ x * (φ x - subMarkovOp B (pD B) h φ volume x)) ≤
      C_E * r ^ d / stableLikeScale β α r := by
    have h1 := hsys.inv_mul_integral_mul_sub_subMarkovOp_le_dirichletForm hB
      (hasCompactSupport_tentCutoff y₀ hr) (lipschitzWith_tentCutoff y₀ hr) hsupp hh
    have h2 := hE r hr y₀
    linarith
  have hreal_bound : (4 * M_φ)⁻¹ * ∫ q, h⁻¹ * (min (φ q.1) (φ q.2) ^ 2 *
        (Real.log (U s q.1) - Real.log (U s q.2)) ^ 2) * pD B h q.1 q.2 ∂μBB ≤
      (G (s + h) - G s) / h + C_E / tentCutoffMass d / stableLikeScale β α r +
        M_φ⁻¹ * η⁻¹ ^ 2 * h⁻¹ * ∫ z in B, (u (s + h) z - u s z) ^ 2 := by
    have hlhs_eq : (4 * M_φ)⁻¹ * ∫ q, h⁻¹ * (min (φ q.1) (φ q.2) ^ 2 *
          (Real.log (U s q.1) - Real.log (U s q.2)) ^ 2) * pD B h q.1 q.2 ∂μBB =
        M_φ⁻¹ * h⁻¹ * ((1 / 4 : ℝ) * ∫ q, min (φ q.1) (φ q.2) ^ 2 *
          (Real.log (U s q.1) - Real.log (U s q.2)) ^ 2 * pD B h q.1 q.2 ∂μBB) := by
      have hfun : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            h⁻¹ * (min (φ q.1) (φ q.2) ^ 2 *
              (Real.log (U s q.1) - Real.log (U s q.2)) ^ 2) * pD B h q.1 q.2) =
          fun q ↦ h⁻¹ * (min (φ q.1) (φ q.2) ^ 2 *
            (Real.log (U s q.1) - Real.log (U s q.2)) ^ 2 * pD B h q.1 q.2) := by
        ext q; ring
      rw [hfun, integral_const_mul]; ring
    have hE_div : M_φ⁻¹ * (C_E * r ^ d / stableLikeScale β α r) =
        C_E / tentCutoffMass d / stableLikeScale β α r := by
      rw [hMφ_eq]
      field_simp [hCφ.ne', (pow_pos hr d).ne', hΦ_pos.ne']
    have hG_div : M_φ⁻¹ * h⁻¹ * I ≤
        (G (s + h) - G s) / h + M_φ⁻¹ * η⁻¹ ^ 2 * h⁻¹ * ∫ z in B, (u (s + h) z - u s z) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hG_step1 (inv_nonneg.mpr hh.le)
      rw [div_eq_inv_mul]
      linarith
    calc (4 * M_φ)⁻¹ * ∫ q, h⁻¹ * (min (φ q.1) (φ q.2) ^ 2 *
            (Real.log (U s q.1) - Real.log (U s q.2)) ^ 2) * pD B h q.1 q.2 ∂μBB
        = M_φ⁻¹ * h⁻¹ * ((1 / 4 : ℝ) * ∫ q, min (φ q.1) (φ q.2) ^ 2 *
            (Real.log (U s q.1) - Real.log (U s q.2)) ^ 2 * pD B h q.1 q.2 ∂μBB) := hlhs_eq
      _ ≤ M_φ⁻¹ * h⁻¹ * (I + 2 * ∫ x in B, φ x * (φ x - subMarkovOp B (pD B) h φ volume x)) :=
          mul_le_mul_of_nonneg_left hcore (by positivity)
      _ = M_φ⁻¹ * h⁻¹ * I +
            M_φ⁻¹ * (2 * (h⁻¹ * ∫ x in B, φ x * (φ x - subMarkovOp B (pD B) h φ volume x))) := by
          ring
      _ ≤ ((G (s + h) - G s) / h + M_φ⁻¹ * η⁻¹ ^ 2 * h⁻¹ * ∫ z in B, (u (s + h) z - u s z) ^ 2) +
            M_φ⁻¹ * (C_E * r ^ d / stableLikeScale β α r) :=
          add_le_add hG_div (mul_le_mul_of_nonneg_left hdir_ub (inv_nonneg.mpr hMφ_pos.le))
      _ = (G (s + h) - G s) / h + C_E / tentCutoffMass d / stableLikeScale β α r +
            M_φ⁻¹ * η⁻¹ ^ 2 * h⁻¹ * ∫ z in B, (u (s + h) z - u s z) ^ 2 := by
          rw [hE_div]; ring
  -- Convert the real inequality to ℝ≥0∞
  have hlog_h_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      h⁻¹ * (min (φ q.1) (φ q.2) ^ 2 * (Real.log (U s q.1) - Real.log (U s q.2)) ^ 2) *
        pD B h q.1 q.2) μBB := by
    have hfun : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          h⁻¹ * (min (φ q.1) (φ q.2) ^ 2 * (Real.log (U s q.1) - Real.log (U s q.2)) ^ 2) *
            pD B h q.1 q.2) =
        fun q ↦ h⁻¹ * (min (φ q.1) (φ q.2) ^ 2 *
          (Real.log (U s q.1) - Real.log (U s q.2)) ^ 2 * pD B h q.1 q.2) := by
      ext q; ring
    rw [hfun]; exact hlog_int.const_mul h⁻¹
  have hlog_h_nn : ∀ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      0 ≤ h⁻¹ * (min (φ q.1) (φ q.2) ^ 2 *
        (Real.log (U s q.1) - Real.log (U s q.2)) ^ 2) * pD B h q.1 q.2 := fun q ↦
    mul_nonneg (mul_nonneg (inv_nonneg.mpr hh.le) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      (hpB.nonneg hh q.1 q.2)
  have hofReal := ENNReal.ofReal_le_ofReal hreal_bound
  rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (4 * M_φ)⁻¹),
    ofReal_integral_eq_lintegral_ofReal hlog_h_int (ae_of_all _ hlog_h_nn)] at hofReal
  simpa only [μBB, μB, Measure.prod_restrict] using hofReal

end NashEntropy

end

end ProbabilityTheory
