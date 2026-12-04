module

public import PaperLib.Probability.StochasticApproximation.CantelliStopping

import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import Mathlib.Analysis.PSeries
import Mathlib.Probability.CondVar

/-!
# Trap Escape under Quadratic Drift Excitation and Linear Conditional Variance

Unstable-zero trap-escape theorems for nonnegative, square-integrable, adapted discrete-time
processes with conditional drift `≥ c_1 * γ_n * X_n + c_0 * γ_n^2` (`c_1 ≥ 0`, `c_0 > 0`) and
conditional second moment `≤ γ_n^2 * (C_1 * X_n + C_2 * γ_n^2)` near `0` under
`c_l / (n + 1) ≤ γ_n ≤ c_u / (n + 1)`:
1. On `{∀ n ≥ N, X_n < η}`, stopping `(1 + λ n X_n)⁻¹` gives a bounded nonnegative
   supermartingale with `∑ (n + 1)⁻¹ 𝔼[Φ_n^2 1_{n < τ}] < ∞`, forcing `n * X_n → ∞` a.s.
2. First entry into `{n * X_n ≥ M}` plus a dyadic doubling cascade with stopped Doob variance
   bounds and conditional Cantelli escape yields `μ {X_n → 0} = 0`.

## Main declarations

* `ProbabilityTheory.trap_escape_of_quadratic_excitation_and_linear_variance`
* `ProbabilityTheory.ae_trap_escape_of_quadratic_excitation_and_linear_variance`
* `ProbabilityTheory.exists_trap_escape_linear_variance_bool`
* `ProbabilityTheory.exists_linear_variance_tendsto_zero_without_excitation_bool`
-/

public section

open MeasureTheory Filter Finset Set Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

/-! ### Step 1: Quadratic excitation forces `n * X n → ∞` on `{X_n < η}` -/

section QuadraticExcitationStep

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}

private noncomputable def shiftFiltration (ℱ : Filtration ℕ mΩ) (N : ℕ) : Filtration ℕ mΩ where
  seq k := ℱ (N + k)
  mono' _ _ hij := ℱ.mono (Nat.add_le_add_left hij N)
  le' k := ℱ.le (N + k)

private lemma inv_one_add_sub_le {lam y y' : ℝ} (hlam : 0 ≤ lam) (hy : 0 ≤ y) (hy' : 0 ≤ y') :
    (1 + lam * y')⁻¹ - (1 + lam * y)⁻¹ ≤
      ((1 + lam * y)⁻¹) ^ 2 * (-lam * (y' - y) + lam ^ 2 * (y' - y) ^ 2) := by
  have ha : 0 < 1 + lam * y := by positivity
  have hb : 1 ≤ 1 + lam * y' := le_add_of_nonneg_right (by positivity)
  have hid : (1 + lam * y')⁻¹ - (1 + lam * y)⁻¹ = ((1 + lam * y)⁻¹) ^ 2 * (-lam * (y' - y)) +
      (lam * (y' - y)) ^ 2 / ((1 + lam * y) ^ 2 * (1 + lam * y')) := by
    field_simp [ha.ne', (zero_lt_one.trans_le hb).ne']; ring
  have hle : (lam * (y' - y)) ^ 2 / ((1 + lam * y) ^ 2 * (1 + lam * y')) ≤
      ((1 + lam * y)⁻¹) ^ 2 * (lam ^ 2 * (y' - y) ^ 2) := by
    rw [inv_pow, ← div_eq_inv_mul, ← mul_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos ha)
      (le_mul_of_one_le_right (sq_nonneg _) hb)
  linarith

private lemma phi_bounds {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 < (1 + lam * (k : ℝ) * x)⁻¹ ∧ (1 + lam * (k : ℝ) * x)⁻¹ ≤ 1 :=
  ⟨inv_pos.mpr (by positivity), inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))⟩

private lemma phi_integrable [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ} (hX_adp : StronglyAdapted ℱ X)
    (hX_nn : ∀ k ω, 0 ≤ X k ω) {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) :
    StronglyMeasurable[ℱ k] (fun ω ↦ (1 + lam * (k : ℝ) * X k ω)⁻¹) ∧
      Integrable (fun ω ↦ (1 + lam * (k : ℝ) * X k ω)⁻¹) μ := by
  have hsm : StronglyMeasurable[ℱ k] (fun ω ↦ (1 + lam * (k : ℝ) * X k ω)⁻¹) :=
    (stronglyMeasurable_const.add
      ((stronglyMeasurable_const.mul stronglyMeasurable_const).mul (hX_adp k))).inv₀
  refine ⟨hsm, (integrable_const (1 : ℝ)).mono' (hsm.mono (ℱ.le k)).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)⟩
  have hbd := phi_bounds hlam k (hX_nn k ω)
  rw [Real.norm_eq_abs, abs_of_nonneg hbd.1.le]; exact hbd.2

private lemma phi_condExp_sub_le [IsProbabilityMeasure μ] {X γ : ℕ → Ω → ℝ}
    {c_l c_u c_1 c_0 C_1 C_2 η lam c_d : ℝ} {n : ℕ} (hX_adp : StronglyAdapted ℱ X)
    (hX_nn : ∀ k ω, 0 ≤ X k ω) (hX_L2 : ∀ k, MemLp (X k) 2 μ) (hcl_pos : 0 < c_l)
    (hc1_nn : 0 ≤ c_1) (hc0_pos : 0 < c_0) (hC1_nn : 0 ≤ C_1) (hC2_nn : 0 ≤ C_2)
    (hlam_pos : 0 < lam) (hlam_A1 : lam * (2 * η + 2 * c_u ^ 2 * C_1) ≤ 1)
    (hcd_eq : c_d = (1 / 2 : ℝ) * lam * c_0 * c_l ^ 2)
    (hN1_thr : lam ^ 2 * (2 * c_u ^ 4 * C_2) / ((n : ℝ) + 1) ≤ c_d)
    (hγ_b : ∀ ω, c_l / ((n : ℝ) + 1) ≤ γ n ω ∧ γ n ω ≤ c_u / ((n : ℝ) + 1))
    (hdrift_n : ∀ᵐ ω ∂μ, X n ω < η →
      c_1 * γ n ω * X n ω + c_0 * (γ n ω) ^ 2 ≤ μ[fun ω' ↦ X (n + 1) ω' - X n ω' | ℱ n] ω)
    (hvar_n : ∀ᵐ ω ∂μ, X n ω < η → μ[fun ω' ↦ (X (n + 1) ω' - X n ω') ^ 2 | ℱ n] ω ≤
      (γ n ω) ^ 2 * (C_1 * X n ω + C_2 * (γ n ω) ^ 2)) :
    ∀ᵐ ω ∂μ, X n ω < η → μ[fun ω' ↦ (1 + lam * ((n : ℝ) + 1) * X (n + 1) ω')⁻¹ -
      (1 + lam * (n : ℝ) * X n ω')⁻¹ | ℱ n] ω ≤
        -(c_d / ((n : ℝ) + 1)) * ((1 + lam * (n : ℝ) * X n ω)⁻¹) ^ 2 := by
  let Φ0 : Ω → ℝ := fun ω ↦ (1 + lam * (n : ℝ) * X n ω)⁻¹
  let Φ1 : Ω → ℝ := fun ω ↦ (1 + lam * ((n : ℝ) + 1) * X (n + 1) ω)⁻¹
  let ΔX : Ω → ℝ := fun ω ↦ X (n + 1) ω - X n ω
  let U : Ω → ℝ := fun ω ↦ X n ω + ((n : ℝ) + 1) * ΔX ω
  obtain ⟨hΦ0_meas, hΦ0_int⟩ := phi_integrable (μ := μ) hX_adp hX_nn hlam_pos.le n
  have hΦ1_int : Integrable Φ1 μ := by
    simpa [Φ1] using (phi_integrable (μ := μ) hX_adp hX_nn hlam_pos.le (n + 1)).2
  have hΔX_L2 : MemLp ΔX 2 μ := (hX_L2 (n + 1)).sub (hX_L2 n)
  have hU_L2 : MemLp U 2 μ := (hX_L2 n).add (hΔX_L2.const_smul ((n : ℝ) + 1))
  let T1 : Ω → ℝ := fun ω ↦ -lam * U ω; let T2 : Ω → ℝ := fun ω ↦ lam ^ 2 * U ω ^ 2
  have hT1_int : Integrable T1 μ := (hU_L2.integrable one_le_two).const_mul (-lam)
  have hT2_int : Integrable T2 μ := hU_L2.integrable_sq.const_mul (lam ^ 2)
  have hrhs_int : Integrable (fun ω ↦ Φ0 ω ^ 2 * (T1 ω + T2 ω)) μ :=
    (hT1_int.add hT2_int).bdd_mul ((hΦ0_meas.pow 2).mono (ℱ.le n)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        have hbd := phi_bounds hlam_pos.le n (hX_nn n ω)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ hbd.1.le hbd.2)
  have hce_mono := condExp_mono (hΦ1_int.sub hΦ0_int) hrhs_int (ae_of_all _ fun ω ↦ by
    have h1 := inv_one_add_sub_le hlam_pos.le (mul_nonneg (Nat.cast_nonneg n) (hX_nn n ω))
      (mul_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) (hX_nn (n + 1) ω))
    have hU_eq : ((n : ℝ) + 1) * X (n + 1) ω - (n : ℝ) * X n ω = U ω := by dsimp [U, ΔX]; ring
    dsimp only [Φ1, Φ0, T1, T2]; simp only [mul_assoc] at h1 ⊢; rwa [← hU_eq]) (m := ℱ n)
  have hpull :=
    condExp_mul_of_stronglyMeasurable_left (hΦ0_meas.pow 2) hrhs_int (hT1_int.add hT2_int)
  have hce_U : μ[U | ℱ n] =ᵐ[μ] fun ω ↦ X n ω + ((n : ℝ) + 1) * μ[ΔX | ℱ n] ω := by
    have hself :=
      condExp_of_stronglyMeasurable (ℱ.le n) (hX_adp n) ((hX_L2 n).integrable one_le_two)
    filter_upwards [condExp_add ((hX_L2 n).integrable one_le_two)
      ((hΔX_L2.integrable one_le_two).const_mul ((n : ℝ) + 1)) (ℱ n),
      condExp_smul ((n : ℝ) + 1) ΔX (ℱ n)] with ω ha hs
    change μ[X n + ((n : ℝ) + 1) • ΔX | ℱ n] ω = _ at ha
    change μ[fun x ↦ ((n : ℝ) + 1) * ΔX x | ℱ n] ω = ((n : ℝ) + 1) * μ[ΔX | ℱ n] ω at hs
    rw [show U = X n + ((n : ℝ) + 1) • ΔX from rfl, ha, Pi.add_apply, congrFun hself ω, hs]
  have hce_U2 : μ[fun ω ↦ U ω ^ 2 | ℱ n] ≤ᵐ[μ] fun ω ↦
      2 * (X n ω) ^ 2 + 2 * ((n : ℝ) + 1) ^ 2 * μ[fun ω' ↦ ΔX ω' ^ 2 | ℱ n] ω := by
    let X2 : Ω → ℝ := fun ω ↦ 2 * (X n ω) ^ 2
    let D2 : Ω → ℝ := fun ω ↦ 2 * ((n : ℝ) + 1) ^ 2 * ΔX ω ^ 2
    have hX2_int : Integrable X2 μ := (hX_L2 n).integrable_sq.const_mul 2
    have hD2_int : Integrable D2 μ := hΔX_L2.integrable_sq.const_mul _
    have hX2_self : μ[X2 | ℱ n] = X2 := condExp_of_stronglyMeasurable (ℱ.le n)
      ((stronglyMeasurable_const.mul ((hX_adp n).pow 2)) : StronglyMeasurable[ℱ n] X2) hX2_int
    have hcm := condExp_mono hU_L2.integrable_sq (hX2_int.add hD2_int) (ae_of_all _ fun ω ↦ by
      change U ω ^ 2 ≤ X2 ω + D2 ω; dsimp only [U, X2, D2]
      nlinarith [sq_nonneg (X n ω - ((n : ℝ) + 1) * ΔX ω)]) (m := ℱ n)
    filter_upwards [hcm, condExp_add hX2_int hD2_int (ℱ n),
      condExp_smul (2 * ((n : ℝ) + 1) ^ 2) (fun ω ↦ ΔX ω ^ 2) (ℱ n)] with ω hm ha hs
    rw [ha, Pi.add_apply, congrFun hX2_self ω,
      show D2 = (2 * ((n : ℝ) + 1) ^ 2) • fun ω' ↦ ΔX ω' ^ 2 from rfl,
      hs, Pi.smul_apply, smul_eq_mul] at hm; exact hm
  have hce_quad : μ[fun ω ↦ T1 ω + T2 ω | ℱ n] =ᵐ[μ]
      fun ω ↦ -lam * μ[U | ℱ n] ω + lam ^ 2 * μ[fun ω' ↦ U ω' ^ 2 | ℱ n] ω := by
    filter_upwards [condExp_add hT1_int hT2_int (ℱ n), condExp_smul (-lam) U (ℱ n),
      condExp_smul (lam ^ 2) (fun ω ↦ U ω ^ 2) (ℱ n)] with ω ha hs1 hs2
    rw [show (fun ω' ↦ T1 ω' + T2 ω') = T1 + T2 from rfl, ha, Pi.add_apply,
      show T1 = (-lam) • U from rfl, show T2 = (lam ^ 2) • fun ω' ↦ U ω' ^ 2 from rfl,
      hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  filter_upwards [hce_mono, hpull, hce_quad, hce_U, hce_U2, hdrift_n, hvar_n] with
    ω hm hp hq hu hu2 hd hv hXlt
  have hnp_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hγ_nn : 0 ≤ γ n ω := (div_nonneg hcl_pos.le hnp_pos.le).trans (hγ_b ω).1
  have hU_lb : X n ω + c_0 * c_l ^ 2 / ((n : ℝ) + 1) ≤ μ[U | ℱ n] ω := by
    have hd_lb : c_0 * (c_l / ((n : ℝ) + 1)) ^ 2 ≤ μ[ΔX | ℱ n] ω := by
      linarith [hd hXlt, mul_nonneg (mul_nonneg hc1_nn hγ_nn) (hX_nn n ω),
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hγ_b ω).1 2) hc0_pos.le]
    have hmul : c_0 * c_l ^ 2 / ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) * μ[ΔX | ℱ n] ω :=
      (by field_simp [hnp_pos.ne'] :
        c_0 * c_l ^ 2 / ((n : ℝ) + 1) =
          ((n : ℝ) + 1) * (c_0 * (c_l / ((n : ℝ) + 1)) ^ 2)).le.trans
        (mul_le_mul_of_nonneg_left hd_lb hnp_pos.le)
    linarith
  have hU2_ub : μ[fun ω' ↦ U ω' ^ 2 | ℱ n] ω ≤
      (2 * η + 2 * c_u ^ 2 * C_1) * X n ω + 2 * c_u ^ 4 * C_2 / ((n : ℝ) + 1) ^ 2 := by
    have hv_ub := (hv hXlt).trans (mul_le_mul (pow_le_pow_left₀ hγ_nn (hγ_b ω).2 2)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hγ_nn (hγ_b ω).2 2) hC2_nn))
      (add_nonneg (mul_nonneg hC1_nn (hX_nn n ω)) (mul_nonneg hC2_nn (sq_nonneg _)))
      (by positivity))
    have hmul : 2 * ((n : ℝ) + 1) ^ 2 * μ[fun ω' ↦ ΔX ω' ^ 2 | ℱ n] ω ≤
        2 * c_u ^ 2 * C_1 * X n ω + 2 * c_u ^ 4 * C_2 / ((n : ℝ) + 1) ^ 2 :=
      (mul_le_mul_of_nonneg_left hv_ub (by positivity)).trans_eq (by field_simp [hnp_pos.ne'])
    nlinarith [hXlt, hX_nn n ω]
  have hquad_le : -lam * μ[U | ℱ n] ω + lam ^ 2 * μ[fun ω' ↦ U ω' ^ 2 | ℱ n] ω ≤
      -(c_d / ((n : ℝ) + 1)) := by
    have h1 := mul_le_mul_of_nonneg_left hU_lb hlam_pos.le
    have h2 := mul_le_mul_of_nonneg_left hU2_ub (sq_nonneg lam)
    have h3 : (lam ^ 2 * (2 * c_u ^ 4 * C_2) / ((n : ℝ) + 1) - lam * c_0 * c_l ^ 2) /
        ((n : ℝ) + 1) = lam ^ 2 * (2 * c_u ^ 4 * C_2 / ((n : ℝ) + 1) ^ 2) -
          lam * (c_0 * c_l ^ 2 / ((n : ℝ) + 1)) := by field_simp [hnp_pos.ne']
    have ht1 : lam * (lam * (2 * η + 2 * c_u ^ 2 * C_1) - 1) * X n ω ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hlam_pos.le (sub_nonpos.mpr hlam_A1)) (hX_nn n ω)
    have ht2 : (lam ^ 2 * (2 * c_u ^ 4 * C_2) / ((n : ℝ) + 1) - lam * c_0 * c_l ^ 2) /
        ((n : ℝ) + 1) ≤ -(c_d / ((n : ℝ) + 1)) := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith [hN1_thr, hcd_eq]) hnp_pos.le
    linarith
  change μ[Φ1 - Φ0 | ℱ n] ω ≤ μ[Φ0 ^ 2 * (fun ω' ↦ T1 ω' + T2 ω') | ℱ n] ω at hm
  rw [hp, Pi.mul_apply, Pi.pow_apply, hq] at hm
  exact hm.trans ((mul_le_mul_of_nonneg_left hquad_le (sq_nonneg (Φ0 ω))).trans_eq (by ring))

private lemma ae_tendsto_mul_atTop_of_eventually_lt [IsProbabilityMeasure μ]
    {X γ : ℕ → Ω → ℝ} {c_l c_u c_1 c_0 C_1 C_2 η : ℝ} {N₀ N : ℕ}
    (hX_adp : StronglyAdapted ℱ X) (hX_nn : ∀ n ω, 0 ≤ X n ω) (hX_L2 : ∀ n, MemLp (X n) 2 μ)
    (hcl_pos : 0 < c_l) (hcu_pos : 0 < c_u) (hc1_nn : 0 ≤ c_1) (hc0_pos : 0 < c_0)
    (hC1_nn : 0 ≤ C_1) (hC2_nn : 0 ≤ C_2) (hη_pos : 0 < η)
    (hγ_bounds : ∀ n : ℕ, ∀ ω, c_l / ((n : ℝ) + 1) ≤ γ n ω ∧ γ n ω ≤ c_u / ((n : ℝ) + 1))
    (hdrift : ∀ n ≥ N₀, ∀ᵐ ω ∂μ, X n ω < η →
      c_1 * γ n ω * X n ω + c_0 * (γ n ω) ^ 2 ≤ μ[fun ω' ↦ X (n + 1) ω' - X n ω' | ℱ n] ω)
    (hvar : ∀ n ≥ N₀, ∀ᵐ ω ∂μ, X n ω < η → μ[fun ω' ↦ (X (n + 1) ω' - X n ω') ^ 2 | ℱ n] ω ≤
      (γ n ω) ^ 2 * (C_1 * X n ω + C_2 * (γ n ω) ^ 2)) (hN : N₀ ≤ N) :
    ∀ᵐ ω ∂μ, (∀ n ≥ N, X n ω < η) → Tendsto (fun n : ℕ ↦ (n : ℝ) * X n ω) atTop atTop := by
  let A₁ : ℝ := 2 * η + 2 * c_u ^ 2 * C_1; let A₂ : ℝ := 2 * c_u ^ 4 * C_2
  have hA1_pos : 0 < A₁ := by positivity
  let lam : ℝ := A₁⁻¹; have hlam_pos : 0 < lam := inv_pos.mpr hA1_pos
  have hlam_A1 : lam * A₁ ≤ 1 := (inv_mul_cancel₀ hA1_pos.ne').le
  let c_d : ℝ := (1 / 2 : ℝ) * lam * c_0 * c_l ^ 2; have hcd_pos : 0 < c_d := by positivity
  obtain ⟨N_thr, hN_thr⟩ := exists_nat_ge (lam ^ 2 * A₂ / c_d); let N₁ : ℕ := max N N_thr
  have hthr_le : ∀ n ≥ N₁, lam ^ 2 * A₂ / ((n : ℝ) + 1) ≤ c_d := fun n hn ↦ by
    have : lam ^ 2 * A₂ / c_d ≤ (n : ℝ) + 1 := by
      have : (N_thr : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ((le_max_right N N_thr).trans hn); linarith
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
      (((div_le_iff₀ hcd_pos).mp this).trans_eq (by ring))
  let Φ : ℕ → Ω → ℝ := fun n ω ↦ (1 + lam * (n : ℝ) * X n ω)⁻¹
  have hΦ_bd : ∀ n ω, 0 < Φ n ω ∧ Φ n ω ≤ 1 := fun n ω ↦ phi_bounds hlam_pos.le n (hX_nn n ω)
  have hΦ_adp : StronglyAdapted ℱ Φ :=
    fun n ↦ (phi_integrable (μ := μ) hX_adp hX_nn hlam_pos.le n).1
  have hΦ_int : ∀ n, Integrable (Φ n) μ :=
    fun n ↦ (phi_integrable (μ := μ) hX_adp hX_nn hlam_pos.le n).2
  let τ_stop : Ω → WithTop ℕ :=
    hittingAfter (fun _ ↦ (N₁ : WithTop ℕ)) (fun _ k ↦ {ω | η ≤ X k ω})
  have hτ_st : IsStoppingTime ℱ τ_stop := isStoppingTime_hittingAfter (isStoppingTime_const ℱ N₁)
    fun _ k _ ↦ measurableSet_le measurable_const (hX_adp k).measurable
  let active (k : ℕ) : Set Ω := {ω | ((N₁ + k : ℕ) : WithTop ℕ) < τ_stop ω}
  have hactive_meas : ∀ k, MeasurableSet[ℱ (N₁ + k)] (active k) :=
    fun k ↦ hτ_st.measurableSet_gt (N₁ + k)
  let Z : ℕ → Ω → ℝ := fun k ω ↦ Φ N₁ ω + ∑ j ∈ Finset.range k,
    (active j).indicator (fun ω' ↦ Φ (N₁ + j + 1) ω' - Φ (N₁ + j) ω') ω
  let D : ℕ → Ω → ℝ := fun k ω ↦
    (active k).indicator (fun ω' ↦ (c_d / (((N₁ + k : ℕ) : ℝ) + 1)) * (Φ (N₁ + k) ω') ^ 2) ω
  have hZ_props : ∀ k ω, (ω ∈ active k → Z k ω = Φ (N₁ + k) ω) ∧ 0 < Z k ω ∧ Z k ω ≤ 1 := by
    intro k ω; induction k with
    | zero => exact ⟨fun _ ↦ by simp [Z], by simp [Z, (hΦ_bd N₁ ω).1], by simp [Z, (hΦ_bd N₁ ω).2]⟩
    | succ k ih =>
      have hZ_step : Z (k + 1) ω =
          Z k ω + (active k).indicator (fun ω' ↦ Φ (N₁ + k + 1) ω' - Φ (N₁ + k) ω') ω := by
        dsimp only [Z]; rw [Finset.sum_range_succ, ← add_assoc]
      by_cases hωk : ω ∈ active k
      · have hZ1 : Z (k + 1) ω = Φ (N₁ + k + 1) ω := by
          rw [hZ_step, Set.indicator_of_mem hωk, ih.1 hωk]; ring
        exact ⟨fun _ ↦ hZ1, hZ1 ▸ (hΦ_bd _ ω).1, hZ1 ▸ (hΦ_bd _ ω).2⟩
      · have hZ1 : Z (k + 1) ω = Z k ω := by rw [hZ_step, Set.indicator_of_notMem hωk, add_zero]
        exact ⟨fun hk1 ↦ absurd ((WithTop.coe_lt_coe.mpr (Nat.lt_succ_self _)).trans hk1) hωk,
          hZ1 ▸ ih.2.1, hZ1 ▸ ih.2.2⟩
  let ℱ' : Filtration ℕ mΩ := shiftFiltration ℱ N₁
  have hZ_adp : StronglyAdapted ℱ' Z := fun k ↦ by
    induction k with
    | zero => rw [show Z 0 = Φ N₁ from funext fun ω ↦ by simp [Z]]; exact hΦ_adp N₁
    | succ k ih =>
      rw [show Z (k + 1) = fun ω ↦ Z k ω + (active k).indicator
          (fun ω' ↦ Φ (N₁ + k + 1) ω' - Φ (N₁ + k) ω') ω from
        funext fun ω ↦ by dsimp only [Z]; rw [Finset.sum_range_succ, ← add_assoc]]
      exact (ih.mono (ℱ.mono (Nat.le_succ _))).add
        (((hΦ_adp (N₁ + k + 1)).sub ((hΦ_adp (N₁ + k)).mono (ℱ.mono (Nat.le_succ _)))).indicator
          (ℱ.mono (Nat.le_succ _) _ (hactive_meas k)))
  have hZ_int : ∀ k, Integrable (Z k) μ := fun k ↦
    (integrable_const (1 : ℝ)).mono' ((hZ_adp k).mono (ℱ'.le k)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hZ_props k ω).2.1.le]; exact (hZ_props k ω).2.2)
  have hD_adp : StronglyAdapted ℱ' D := fun k ↦
    (stronglyMeasurable_const.mul ((hΦ_adp (N₁ + k)).pow 2)).indicator (hactive_meas k)
  have hD_nn : ∀ k ω, 0 ≤ D k ω := fun k ω ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) ω
  have hD_int : ∀ k, Integrable (D k) μ := fun k ↦
    (integrable_const (c_d / (((N₁ + k : ℕ) : ℝ) + 1))).mono'
      ((hD_adp k).mono (ℱ'.le k)).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hD_nn k ω)]; dsimp only [D]
        by_cases hω : ω ∈ active k
        · rw [Set.indicator_of_mem hω]
          exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (hΦ_bd _ ω).1.le (hΦ_bd _ ω).2)
        · rw [Set.indicator_of_notMem hω]; positivity)
  have hcond_step : ∀ k : ℕ, μ[fun ω ↦ Z (k + 1) ω - Z k ω | ℱ' k] ≤ᵐ[μ] fun ω ↦ -D k ω := by
    intro k; let dΦ : Ω → ℝ := Φ (N₁ + k + 1) - Φ (N₁ + k)
    rw [show (fun ω ↦ Z (k + 1) ω - Z k ω) = (active k).indicator dΦ from funext fun ω ↦ by
      by_cases hω : ω ∈ active k <;> simp [Z, dΦ, Finset.sum_range_succ, hω]]
    filter_upwards [condExp_indicator ((hΦ_int (N₁ + k + 1)).sub (hΦ_int (N₁ + k)) :
        Integrable dΦ μ) (hactive_meas k),
      phi_condExp_sub_le (n := N₁ + k) hX_adp hX_nn hX_L2 hcl_pos hc1_nn hc0_pos
        hC1_nn hC2_nn hlam_pos hlam_A1 rfl (hthr_le (N₁ + k) (by omega))
        (hγ_bounds (N₁ + k)) (hdrift (N₁ + k) (by omega)) (hvar (N₁ + k) (by omega))]
      with ω hind hstep
    rw [show ℱ' k = ℱ (N₁ + k) from rfl, hind]
    by_cases hω : ω ∈ active k
    · rw [Set.indicator_of_mem hω]
      have hX_lt : X (N₁ + k) ω < η := lt_of_not_ge fun hge ↦ notMem_of_lt_hittingAfter
        (P := fun _ j ↦ {ω' | η ≤ X j ω'}) (WithTop.coe_le_coe.mpr (Nat.le_add_right N₁ k)) hω hge
      have hstep_eq : Φ (N₁ + k + 1) - Φ (N₁ + k) = fun ω' ↦
          (1 + lam * (((N₁ + k : ℕ) : ℝ) + 1) * X (N₁ + k + 1) ω')⁻¹ -
            (1 + lam * ((N₁ + k : ℕ) : ℝ) * X (N₁ + k) ω')⁻¹ := by
        ext ω'; dsimp only [Φ, Pi.sub_apply]; push_cast; ring
      have hD_eq : D k ω = (1 / 2 * lam * c_0 * c_l ^ 2 / (((N₁ + k : ℕ) : ℝ) + 1)) *
          (1 + lam * ((N₁ + k : ℕ) : ℝ) * X (N₁ + k) ω)⁻¹ ^ 2 := by
        dsimp only [D, Φ, c_d]; rw [Set.indicator_of_mem hω]
      rw [hstep_eq, hD_eq]; exact (hstep hX_lt).trans_eq (by ring)
    · simp [D, hω]
  have hZ_super : Supermartingale Z ℱ' μ := supermartingale_nat hZ_adp hZ_int fun k ↦ by
    let dZ : Ω → ℝ := Z (k + 1) - Z k
    rw [show Z (k + 1) = Z k + dZ from funext fun ω ↦ by simp [dZ]]
    have hself := condExp_of_stronglyMeasurable (ℱ'.le k) (hZ_adp k) (hZ_int k)
    filter_upwards [condExp_add (hZ_int k) ((hZ_int (k + 1)).sub (hZ_int k)) (ℱ' k),
      hcond_step k] with ω ha hs
    change μ[Z (k + 1) - Z k | ℱ' k] ω ≤ -D k ω at hs
    rw [ha, Pi.add_apply, congrFun hself ω]; have := hD_nn k ω; linarith
  have hsum_D_le : ∀ m : ℕ, ∑ k ∈ Finset.range m, ∫ ω, D k ω ∂μ ≤ 1 := fun m ↦ by
    have hint_le : ∀ k : ℕ, ∫ ω, D k ω ∂μ ≤ ∫ ω, Z k ω ∂μ - ∫ ω, Z (k + 1) ω ∂μ := fun k ↦ by
      have h1 := integral_mono_ae integrable_condExp (hD_int k).neg (hcond_step k)
      simp only [Pi.neg_apply, integral_neg, integral_condExp (ℱ'.le k),
        integral_sub (hZ_int (k + 1)) (hZ_int k)] at h1; linarith
    have hZ0 : ∫ ω, Z 0 ω ∂μ ≤ 1 := by
      simpa using integral_mono (hZ_int 0) (integrable_const (1 : ℝ)) fun ω ↦ (hZ_props 0 ω).2.2
    have hZm : 0 ≤ ∫ ω, Z m ω ∂μ := integral_nonneg fun ω ↦ (hZ_props m ω).2.1.le
    calc ∑ k ∈ Finset.range m, ∫ ω, D k ω ∂μ
        ≤ ∑ k ∈ Finset.range m, (∫ ω, Z k ω ∂μ - ∫ ω, Z (k + 1) ω ∂μ) :=
          Finset.sum_le_sum fun k _ ↦ hint_le k
      _ = ∫ ω, Z 0 ω ∂μ - ∫ ω, Z m ω ∂μ := Finset.sum_range_sub' (fun k ↦ ∫ ω, Z k ω ∂μ) m
      _ ≤ 1 := by linarith
  have hD_ae_sum := ae_summable_of_nonneg_of_summable_integral hD_int
    (fun k ↦ ae_of_all _ (hD_nn k))
    (summable_of_sum_range_le (fun k ↦ integral_nonneg (hD_nn k)) hsum_D_le)
  filter_upwards [hD_ae_sum, hZ_super.exists_nonneg_ae_tendsto
    (fun k ↦ ae_of_all _ fun ω ↦ (hZ_props k ω).2.1.le)] with ω hD_sum ⟨z, hz_nn, hZ_lim⟩ hE_N
  have hτ_top : τ_stop ω = ⊤ := by
    by_contra hne; obtain ⟨_, hk_ge, hk_mem⟩ := hittingAfter_mem_of_ne_top hne
    exact absurd (hE_N _ ((le_max_left N N_thr).trans hk_ge)) (not_lt_of_ge hk_mem)
  have hall_act : ∀ k, ω ∈ active k := fun k ↦ by
    change ((N₁ + k : ℕ) : WithTop ℕ) < τ_stop ω; rw [hτ_top]; exact WithTop.coe_lt_top _
  have hz_zero : z = 0 := by
    by_contra hne; have hz_pos : 0 < z := lt_of_le_of_ne hz_nn (Ne.symm hne)
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hZ_lim.eventually (Ici_mem_nhds (half_lt_self hz_pos)))
    have hD_ge : ∀ k ≥ K, c_d * (z / 2) ^ 2 * (((N₁ + k : ℕ) : ℝ) + 1)⁻¹ ≤ D k ω := fun k hk ↦ by
      dsimp only [D]; rw [Set.indicator_of_mem (hall_act k)]
      have hZ_ge : z / 2 ≤ Φ (N₁ + k) ω := by rw [← (hZ_props k ω).1 (hall_act k)]; exact hK k hk
      have hmul := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hZ_ge 2)
        (by positivity : (0 : ℝ) ≤ c_d / (((N₁ + k : ℕ) : ℝ) + 1))
      linarith [show c_d / (((N₁ + k : ℕ) : ℝ) + 1) * (z / 2) ^ 2 =
        c_d * (z / 2) ^ 2 * (((N₁ + k : ℕ) : ℝ) + 1)⁻¹ by ring]
    have hinv_tail : Summable (fun k : ℕ ↦ (((N₁ + k : ℕ) : ℝ) + 1)⁻¹) := by
      have htail : Summable
          (fun k : ℕ ↦ (c_d * (z / 2) ^ 2) * (((N₁ + (k + K) : ℕ) : ℝ) + 1)⁻¹) :=
        Summable.of_nonneg_of_le (fun _ ↦ by positivity)
          (fun k ↦ hD_ge (k + K) (Nat.le_add_left K k)) ((summable_nat_add_iff K).mpr hD_sum)
      exact (summable_nat_add_iff K).mp ((htail.mul_left (c_d * (z / 2) ^ 2)⁻¹).congr fun k ↦ by
        rw [← mul_assoc, inv_mul_cancel₀ (by positivity : 0 < c_d * (z / 2) ^ 2).ne', one_mul])
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff (N₁ + 1)).mp
      (hinv_tail.congr fun k ↦ by congr 1; push_cast; ring))
  have hΦ_tend : Tendsto (fun n : ℕ ↦ Φ n ω) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat N₁).mp ((hz_zero ▸ hZ_lim).congr fun k ↦ by
      rw [(hZ_props k ω).1 (hall_act k), Nat.add_comm N₁ k])
  rw [tendsto_atTop_atTop]; intro M; let M' : ℝ := max M 1
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (hΦ_tend.eventually (Iio_mem_nhds (by dsimp only [M']; positivity : 0 < (1 + lam * M')⁻¹)))
  refine ⟨K, fun n hn ↦ ?_⟩
  have hinv : 1 + lam * M' < 1 + lam * (n : ℝ) * X n ω :=
    (inv_lt_inv₀ (by have := hX_nn n ω; positivity) (by dsimp only [M']; positivity)).mp (hK n hn)
  exact (le_max_left M 1).trans ((lt_of_mul_lt_mul_left (by linarith) hlam_pos.le).le)

end QuadraticExcitationStep

/-! ### Step 2: Doob decomposition, doubling cascade, and trap escape -/

section DoublingEscapeStep

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}

private lemma doob_decomp_of_quadratic_excitation [IsProbabilityMeasure μ]
    {X γ : ℕ → Ω → ℝ} {c_l c_u c_1 c_0 C_1 C_2 η : ℝ} {N₀ : ℕ}
    (hX_adp : StronglyAdapted ℱ X) (hX_nn : ∀ n ω, 0 ≤ X n ω) (hX_L2 : ∀ n, MemLp (X n) 2 μ)
    (hcl_pos : 0 < c_l) (hc1_nn : 0 ≤ c_1) (hc0_pos : 0 < c_0) (hC1_nn : 0 ≤ C_1) (hC2_nn : 0 ≤ C_2)
    (hγ_bounds : ∀ n : ℕ, ∀ ω, c_l / ((n : ℝ) + 1) ≤ γ n ω ∧ γ n ω ≤ c_u / ((n : ℝ) + 1))
    (hdrift : ∀ n ≥ N₀, ∀ᵐ ω ∂μ, X n ω < η →
      c_1 * γ n ω * X n ω + c_0 * (γ n ω) ^ 2 ≤ μ[fun ω' ↦ X (n + 1) ω' - X n ω' | ℱ n] ω)
    (hvar : ∀ n ≥ N₀, ∀ᵐ ω ∂μ, X n ω < η → μ[fun ω' ↦ (X (n + 1) ω' - X n ω') ^ 2 | ℱ n] ω ≤
      (γ n ω) ^ 2 * (C_1 * X n ω + C_2 * (γ n ω) ^ 2)) :
    ∃ drift d : ℕ → Ω → ℝ, (∀ n ω, X (n + 1) ω - X n ω = drift n ω + d n ω) ∧
      IsMartingaleDifference d ℱ μ ∧ (∀ n, MemLp (d n) 2 μ) ∧
      (∀ᵐ ω ∂μ, ∀ n ≥ N₀, X n ω < η → 0 ≤ drift n ω) ∧
      (∀ n ≥ N₀, ∀ᵐ ω ∂μ, X n ω < η → μ[fun ω' ↦ (d n ω') ^ 2 | ℱ n] ω ≤
        (c_u / ((n : ℝ) + 1)) ^ 2 * (C_1 * X n ω + C_2 * (c_u / ((n : ℝ) + 1)) ^ 2)) := by
  let ΔX : ℕ → Ω → ℝ := fun n ω ↦ X (n + 1) ω - X n ω
  let drift : ℕ → Ω → ℝ := fun n ↦ μ[ΔX n | ℱ n]; let d : ℕ → Ω → ℝ := fun n ω ↦ ΔX n ω - drift n ω
  have hΔX_L2 : ∀ n, MemLp (ΔX n) 2 μ := fun n ↦ (hX_L2 (n + 1)).sub (hX_L2 n)
  have hd_L2 : ∀ n, MemLp (d n) 2 μ := fun n ↦ (hΔX_L2 n).sub ((hΔX_L2 n).condExp one_le_two)
  have hd_md : IsMartingaleDifference d ℱ μ := by
    rw [isMartingaleDifference_iff]
    refine ⟨fun n ↦ ((hX_adp (n + 1)).sub ((hX_adp n).mono (ℱ.mono (Nat.le_succ n)))).sub
        (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ n))),
      fun n ↦ (hd_L2 n).integrable one_le_two, fun n ↦ ?_⟩
    have hself := condExp_of_stronglyMeasurable (ℱ.le n) stronglyMeasurable_condExp
      (integrable_condExp : Integrable (drift n) μ)
    filter_upwards [condExp_sub ((hΔX_L2 n).integrable one_le_two)
      (integrable_condExp : Integrable (drift n) μ) (ℱ n)] with ω hsub
    simp only [Pi.zero_apply]; change μ[ΔX n - drift n | ℱ n] ω = 0
    rw [hsub, Pi.sub_apply, congrFun hself ω, sub_self]
  have hdrift_ae : ∀ᵐ ω ∂μ, ∀ n ≥ N₀, X n ω < η → 0 ≤ drift n ω := by
    rw [ae_all_iff]; intro n; by_cases hn : N₀ ≤ n
    · filter_upwards [hdrift n hn] with ω hω _ hXlt
      have hγ_nn : 0 ≤ γ n ω :=
        (div_nonneg hcl_pos.le (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)).trans (hγ_bounds n ω).1
      exact (add_nonneg (mul_nonneg (mul_nonneg hc1_nn hγ_nn) (hX_nn n ω))
        (mul_nonneg hc0_pos.le (sq_nonneg _))).trans (hω hXlt)
    · exact ae_of_all _ fun _ h _ ↦ absurd h hn
  have hvar_d : ∀ n ≥ N₀, ∀ᵐ ω ∂μ, X n ω < η →
      μ[fun ω' ↦ (d n ω') ^ 2 | ℱ n] ω ≤
        (c_u / ((n : ℝ) + 1)) ^ 2 * (C_1 * X n ω + C_2 * (c_u / ((n : ℝ) + 1)) ^ 2) := fun n hn ↦ by
    filter_upwards [condVar_ae_le_condExp_sq (ℱ.le n) (hΔX_L2 n), hvar n hn]
      with ω hcvω hvω hXlt
    have hγ_nn : 0 ≤ γ n ω :=
      (div_nonneg hcl_pos.le (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)).trans (hγ_bounds n ω).1
    exact (hcvω : μ[fun ω' ↦ (d n ω') ^ 2 | ℱ n] ω ≤ _).trans ((hvω hXlt).trans (mul_le_mul
      (pow_le_pow_left₀ hγ_nn (hγ_bounds n ω).2 2)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hγ_nn (hγ_bounds n ω).2 2) hC2_nn))
      (add_nonneg (mul_nonneg hC1_nn (hX_nn n ω)) (mul_nonneg hC2_nn (sq_nonneg _)))
      (by positivity)))
  exact ⟨drift, d, fun n ω ↦ by dsimp only [d, ΔX]; ring, hd_md, hd_L2, hdrift_ae, hvar_d⟩

private lemma summable_inv_nat_add_one_pow {p : ℕ} (hp : 1 < p) :
    Summable (fun j : ℕ ↦ ((j : ℝ) + 1)⁻¹ ^ p) :=
  ((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr hp)).congr fun j ↦ by
    push_cast; rw [← inv_pow]

private lemma inv_sq_and_fourth_tsum_le {L : ℕ} (hL : 2 ≤ L) {u1 u2 : ℝ}
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) :
    Summable (fun j : ℕ ↦
        if L ≤ j then ((j : ℝ) + 1)⁻¹ ^ 2 * u1 + ((j : ℝ) + 1)⁻¹ ^ 4 * u2 else 0) ∧
      (∑' j : ℕ, if L ≤ j then ((j : ℝ) + 1)⁻¹ ^ 2 * u1 + ((j : ℝ) + 1)⁻¹ ^ 4 * u2 else 0) ≤
        u1 * (L : ℝ)⁻¹ + u2 * (L : ℝ)⁻¹ ^ 3 := by
  have hg4 := summable_inv_nat_add_one_pow (by norm_num : 1 < 4)
  obtain ⟨hs1, heq1⟩ :=
    summable_and_tsum_if_ge_mul L (summable_inv_nat_add_one_pow (by norm_num : 1 < 2)) u1
  obtain ⟨hs2, heq2⟩ := summable_and_tsum_if_ge_mul L hg4 u2
  rw [show (fun j : ℕ ↦
      if L ≤ j then ((j : ℝ) + 1)⁻¹ ^ 2 * u1 + ((j : ℝ) + 1)⁻¹ ^ 4 * u2 else 0) = fun j ↦
      (if L ≤ j then ((j : ℝ) + 1)⁻¹ ^ 2 * u1 else 0) +
        (if L ≤ j then ((j : ℝ) + 1)⁻¹ ^ 4 * u2 else 0) from funext fun j ↦ by split_ifs <;> ring]
  refine ⟨hs1.add hs2, ?_⟩; rw [hs1.tsum_add hs2, heq1, heq2]
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL1 : (1 : ℝ) < ((L + 1 : ℕ) : ℝ) + 0 := by exact_mod_cast (by omega : 1 < L + 1)
  have htsum := tsum_inv_sq_nat_add_le (N := L + 1) (by omega)
  simp only [Nat.add_sub_cancel] at htsum
  have htail2 : (∑' j : ℕ, (((j + L : ℕ) : ℝ) + 1)⁻¹ ^ 2) ≤ (L : ℝ)⁻¹ :=
    htsum.trans_eq' (tsum_congr fun j ↦ by congr 2; push_cast; ring)
  have htail4 : (∑' j : ℕ, (((j + L : ℕ) : ℝ) + 1)⁻¹ ^ 4) ≤ (L : ℝ)⁻¹ ^ 3 := by
    have hle_j : ∀ j : ℕ, (((j + L : ℕ) : ℝ) + 1)⁻¹ ^ 4 ≤
        (L : ℝ)⁻¹ ^ 2 * ((j + (L + 1) : ℕ) : ℝ)⁻¹ ^ 2 := fun j ↦ by
      have hsq : (((j + L : ℕ) : ℝ) + 1)⁻¹ ^ 2 ≤ (L : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity)
        (inv_anti₀ hL_pos (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])) 2
      have heq : (((j + L : ℕ) : ℝ) + 1)⁻¹ ^ 2 = ((j + (L + 1) : ℕ) : ℝ)⁻¹ ^ 2 := by
        congr 2; push_cast; ring
      rw [← heq]; nlinarith [sq_nonneg (((j + L : ℕ) : ℝ) + 1)⁻¹]
    have hs_rhs : Summable (fun j : ℕ ↦ (L : ℝ)⁻¹ ^ 2 * ((j + (L + 1) : ℕ) : ℝ)⁻¹ ^ 2) := by
      simpa only [add_zero] using (summable_inv_sq_nat_add_real hL1).mul_left ((L : ℝ)⁻¹ ^ 2)
    have h1 :=
      (((summable_nat_add_iff L).mpr hg4).tsum_le_tsum hle_j hs_rhs).trans_eq tsum_mul_left
    exact (h1.trans (mul_le_mul_of_nonneg_left htsum (sq_nonneg _))).trans_eq (by ring)
  exact add_le_add (mul_le_mul_of_nonneg_left htail2 hu1) (mul_le_mul_of_nonneg_left htail4 hu2)

private lemma stage_condExp_var_le [IsProbabilityMeasure μ]
    {X d : ℕ → Ω → ℝ} {c_u C_1 C_2 η : ℝ} {n₀ : ℕ} {Hk : Set Ω} {τk T_H : Ω → WithTop ℕ}
    (hX_adp : StronglyAdapted ℱ X) (hX_nn : ∀ n ω, 0 ≤ X n ω) (hcu_pos : 0 < c_u)
    (hC1_nn : 0 ≤ C_1) (hC2_nn : 0 ≤ C_2) (hη_pos : 0 < η) (hn0_ge : 2 ≤ n₀)
    (hd_md : IsMartingaleDifference d ℱ μ) (hd_L2 : ∀ j, MemLp (d j) 2 μ)
    (hvar_d : ∀ j ≥ n₀, ∀ᵐ ω ∂μ, X j ω < η →
      μ[fun ω' ↦ (d j ω') ^ 2 | ℱ j] ω ≤
        (c_u / ((j : ℝ) + 1)) ^ 2 * (C_1 * X j ω + C_2 * (c_u / ((j : ℝ) + 1)) ^ 2))
    (hτk_st : IsStoppingTime ℱ τk) (hT_H_st : IsStoppingTime ℱ T_H) (hτ_le_TH : τk ≤ T_H)
    (hHk_st : MeasurableSet[hτk_st.measurableSpace] Hk)
    (hHk_props : ∀ ω ∈ Hk, τk ω ≠ ⊤ ∧ n₀ ≤ (τk ω).untopA ∧ stoppedValue X τk ω < η)
    (hinterval_props : ∀ (j : ℕ) ω, τk ω ≤ (j : WithTop ℕ) ∧ (j : WithTop ℕ) < T_H ω →
      ω ∈ Hk ∧ n₀ ≤ j ∧ X j ω < min (2 * stoppedValue X τk ω) η) :
    ∃ ΔM invτ : Ω → ℝ, MemLp ΔM 2 μ ∧
      (∀ᵐ ω ∂μ, T_H ω ≠ ⊤ → ΔM ω = ∑ j ∈ Finset.Ico (τk ω).untopA (T_H ω).untopA, d j ω) ∧
      μ[ΔM | hτk_st.measurableSpace] =ᵐ[μ] 0 ∧
      (∀ ω ∈ Hk, invτ ω = ((τk ω).untopA : ℝ)⁻¹) ∧ (∀ ω, 0 ≤ invτ ω ∧ invτ ω ≤ 1) ∧
      μ[fun ω ↦ (ΔM ω) ^ 2 | hτk_st.measurableSpace] ≤ᵐ[μ]
        Hk.indicator fun ω ↦ 2 * c_u ^ 2 * C_1 * stoppedValue X τk ω * invτ ω +
          c_u ^ 4 * C_2 * invτ ω ^ 3 := by
  let : TopologicalSpace ℕ := ⊥; have : DiscreteTopology ℕ := ⟨rfl⟩
  have hXτ_sm : StronglyMeasurable[hτk_st.measurableSpace] (stoppedValue X τk) :=
    (measurable_stoppedValue hX_adp.isStronglyProgressive_of_discrete hτk_st).stronglyMeasurable
  let g_inv : ℕ → Ω → ℝ := fun k _ ↦ if k = 0 then 0 else (k : ℝ)⁻¹
  let invτ : Ω → ℝ := stoppedValue g_inv τk
  have hg_adp : StronglyAdapted ℱ g_inv := fun _ ↦ stronglyMeasurable_const
  have hinv_sm : StronglyMeasurable[hτk_st.measurableSpace] invτ :=
    (measurable_stoppedValue hg_adp.isStronglyProgressive_of_discrete hτk_st).stronglyMeasurable
  have hinv_eq : ∀ ω ∈ Hk, invτ ω = ((τk ω).untopA : ℝ)⁻¹ := fun ω hω ↦ by
    have hge : 2 ≤ (τk ω).untopA := hn0_ge.trans (hHk_props ω hω).2.1
    dsimp only [invτ, stoppedValue, g_inv]; rw [ite_eq_right (by omega)]
  have hinv_bd : ∀ ω, 0 ≤ invτ ω ∧ invτ ω ≤ 1 := fun ω ↦ by
    dsimp only [invτ, stoppedValue, g_inv]; split_ifs with h
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨by positivity, inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero h))⟩
  let U1 : Ω → ℝ := fun ω ↦ 2 * c_u ^ 2 * C_1 * stoppedValue X τk ω
  let U2 : ℝ := c_u ^ 4 * C_2
  let V : Ω → ℝ := Hk.indicator fun ω ↦ U1 ω * invτ ω + U2 * invτ ω ^ 3
  have hU1_bd : ∀ ω, 0 ≤ U1 ω ∧ (ω ∈ Hk → U1 ω ≤ 2 * c_u ^ 2 * C_1 * η) := fun ω ↦
    ⟨by dsimp only [U1, stoppedValue]; have := hX_nn (τk ω).untopA ω; positivity,
      fun hω ↦ mul_le_mul_of_nonneg_left (hHk_props ω hω).2.2.le (by positivity)⟩
  have hU2_nn : 0 ≤ U2 := by positivity
  have hV_sm : StronglyMeasurable[hτk_st.measurableSpace] V :=
    (((stronglyMeasurable_const.mul hXτ_sm).mul hinv_sm).add
      (stronglyMeasurable_const.mul (hinv_sm.pow 3))).indicator hHk_st
  have hV_int : Integrable V μ :=
    (integrable_const (2 * c_u ^ 2 * C_1 * η + U2)).mono'
      (hV_sm.mono hτk_st.measurableSpace_le).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
        dsimp only [V]; by_cases hω : ω ∈ Hk
        · rw [Set.indicator_of_mem hω, Real.norm_eq_abs, abs_of_nonneg (add_nonneg
            (mul_nonneg (hU1_bd ω).1 (hinv_bd ω).1) (by have := (hinv_bd ω).1; positivity))]
          have h2 : U2 * invτ ω ^ 3 ≤ U2 :=
            mul_le_of_le_one_right hU2_nn (pow_le_one₀ (hinv_bd ω).1 (hinv_bd ω).2)
          nlinarith [(hU1_bd ω).1, (hU1_bd ω).2 hω, (hinv_bd ω).2]
        · rw [Set.indicator_of_notMem hω, norm_zero]; positivity)
  have hHk_m0 : MeasurableSet Hk := hτk_st.measurableSpace_le _ hHk_st
  let f : ℕ → Ω → ℝ := fun j ↦ (Hk ∩ {ω | τk ω ≤ (j : WithTop ℕ)}).indicator fun ω ↦
    ((j : ℝ) + 1)⁻¹ ^ 2 * U1 ω + ((j : ℝ) + 1)⁻¹ ^ 4 * U2
  have hf_nn : ∀ j ω, 0 ≤ f j ω := fun j ω ↦ Set.indicator_nonneg
    (fun ω' _ ↦ add_nonneg (mul_nonneg (sq_nonneg _) (hU1_bd ω').1) (by positivity)) ω
  have hf_le : ∀ j ω, f j ω ≤ ((j : ℝ) + 1)⁻¹ ^ 2 * (2 * c_u ^ 2 * C_1 * η) +
      ((j : ℝ) + 1)⁻¹ ^ 4 * U2 := fun j ω ↦ by
    dsimp only [f]; by_cases hω : ω ∈ Hk ∩ {ω' | τk ω' ≤ (j : WithTop ℕ)}
    · rw [Set.indicator_of_mem hω]
      exact add_le_add (mul_le_mul_of_nonneg_left ((hU1_bd ω).2 hω.1) (sq_nonneg _)) le_rfl
    · rw [Set.indicator_of_notMem hω]; positivity
  have hf_int : ∀ j, Integrable (f j) μ := fun j ↦
    (integrable_const _).mono' ((((stronglyMeasurable_const.mul (stronglyMeasurable_const.mul
      (hXτ_sm.mono hτk_st.measurableSpace_le))).add stronglyMeasurable_const).indicator
      (hHk_m0.inter (ℱ.le j _ (hτk_st j)))).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn j ω)]; exact hf_le j ω)
  have hf_sum_int : Summable (fun j ↦ ∫ ω, f j ω ∂μ) := Summable.of_nonneg_of_le
    (fun j ↦ integral_nonneg (hf_nn j))
    (fun j ↦ by simpa using integral_mono (hf_int j) (integrable_const _) (hf_le j))
    (((summable_inv_nat_add_one_pow (by norm_num : 1 < 2)).mul_right _).add
      ((summable_inv_nat_add_one_pow (by norm_num : 1 < 4)).mul_right _))
  let I (j : ℕ) : Set Ω := {ω' | τk ω' ≤ (j : WithTop ℕ) ∧ (j : WithTop ℕ) < T_H ω'}
  have hI_meas : ∀ j, MeasurableSet[ℱ j] (I j) :=
    fun j ↦ (hτk_st j).inter (hT_H_st.measurableSet_gt j)
  have hint_dj : ∀ (A : Set Ω), MeasurableSet[hτk_st.measurableSpace] A → ∀ j : ℕ,
      ∫ ω in A ∩ I j, (d j ω) ^ 2 ∂μ ≤ ∫ ω in A, f j ω ∂μ := fun A hA j ↦ by
    let J : Set Ω := A ∩ I j; change ∫ ω in J, (d j ω) ^ 2 ∂μ ≤ ∫ ω in A, f j ω ∂μ
    by_cases hnj : n₀ ≤ j
    · have hJ_Fj : MeasurableSet[ℱ j] J :=
        (show J = (A ∩ {ω | τk ω ≤ (j : WithTop ℕ)}) ∩ {ω | (j : WithTop ℕ) < T_H ω} by
          ext ω; simp [J, I, and_assoc]) ▸ (hA.2 j).inter (hT_H_st.measurableSet_gt j)
      have hJ_m0 : MeasurableSet J := ℱ.le j _ hJ_Fj
      have hA_m0 : MeasurableSet A := hτk_st.measurableSpace_le _ hA
      rw [← setIntegral_condExp (ℱ.le j) (hd_L2 j).integrable_sq hJ_Fj,
        ← integral_indicator hJ_m0, ← integral_indicator hA_m0]
      refine integral_mono_ae (integrable_condExp.indicator hJ_m0) ((hf_int j).indicator hA_m0) ?_
      filter_upwards [hvar_d j hnj] with ω hv
      by_cases hωJ : ω ∈ J
      · obtain ⟨hωH, _, hXj_lt⟩ := hinterval_props j ω hωJ.2
        rw [Set.indicator_of_mem hωJ, Set.indicator_of_mem hωJ.1]
        dsimp only [f]; rw [Set.indicator_of_mem (⟨hωH, hωJ.2.1⟩ : ω ∈ Hk ∩ _)]
        have hp1 : (c_u / ((j : ℝ) + 1)) ^ 2 * (C_1 * X j ω) ≤ ((j : ℝ) + 1)⁻¹ ^ 2 * U1 ω := by
          rw [show (c_u / ((j : ℝ) + 1)) ^ 2 * (C_1 * X j ω) =
            ((j : ℝ) + 1)⁻¹ ^ 2 * (c_u ^ 2 * (C_1 * X j ω)) by ring]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _); dsimp only [U1]
          linarith [mul_le_mul_of_nonneg_left (hXj_lt.trans_le (min_le_left _ _)).le
            (mul_nonneg (sq_nonneg c_u) hC1_nn)]
        refine (hv (hXj_lt.trans_le (min_le_right _ _))).trans ?_
        rw [mul_add]; exact add_le_add hp1 (by dsimp only [U2]; ring_nf; rfl)
      · rw [Set.indicator_of_notMem hωJ]; by_cases hωA : ω ∈ A
        · rw [Set.indicator_of_mem hωA]; exact hf_nn j ω
        · simp [hωA]
    · have hJ_empty : J = ∅ := by
        ext ω; simp only [J, I, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_and]; exact fun _ h1 h2 ↦ hnj (hinterval_props j ω ⟨h1, h2⟩).2.1
      rw [hJ_empty, setIntegral_empty]
      exact setIntegral_nonneg (hτk_st.measurableSpace_le _ hA) fun ω _ ↦ hf_nn j ω
  have hsum_dj : Summable (fun j : ℕ ↦ ∫ ω, (I j).indicator (fun ω' ↦ (d j ω') ^ 2) ω ∂μ) :=
    Summable.of_nonneg_of_le (fun j ↦ integral_nonneg fun ω ↦ by
      by_cases hω : ω ∈ I j <;> simp [hω, sq_nonneg]) (fun j ↦ by
        rw [integral_indicator (ℱ.le j _ (hI_meas j)), ← Set.univ_inter (I j)]
        simpa using hint_dj Set.univ MeasurableSet.univ j) hf_sum_int
  obtain ⟨ΔM, hΔM_L2, hΔM_eq, hΔM_zero, hΔM_var⟩ :=
    exists_stopped_martingaleSum_memLp_two hd_md hd_L2 hτk_st hT_H_st hτ_le_TH hsum_dj
  refine ⟨ΔM, invτ, hΔM_L2, hΔM_eq, hΔM_zero, hinv_eq, hinv_bd,
    condExp_le_of_forall_setIntegral_le hτk_st.measurableSpace_le hΔM_L2.integrable_sq
      hV_sm hV_int fun A hA ↦ ?_⟩
  rw [hΔM_var A hA]; have hA_m0 : MeasurableSet A := hτk_st.measurableSpace_le _ hA
  have hsum_lhs : Summable (fun j : ℕ ↦ ∫ ω in A ∩ I j, (d j ω) ^ 2 ∂μ) :=
    Summable.of_nonneg_of_le
      (fun j ↦ setIntegral_nonneg (hA_m0.inter (ℱ.le j _ (hI_meas j))) fun _ _ ↦ sq_nonneg _)
      (fun j ↦ by
        have hm := ℱ.le j _ (hI_meas j); rw [← integral_indicator (hA_m0.inter hm)]
        exact integral_mono ((hd_L2 j).integrable_sq.indicator (hA_m0.inter hm))
          ((hd_L2 j).integrable_sq.indicator hm)
          (Set.indicator_le_indicator_of_subset Set.inter_subset_right (fun _ ↦ sq_nonneg _)))
      hsum_dj
  have hsum_f_A : Summable (fun j : ℕ ↦ ∫ ω in A, f j ω ∂μ) :=
    Summable.of_nonneg_of_le (fun j ↦ setIntegral_nonneg hA_m0 fun _ _ ↦ hf_nn j _) (fun j ↦ by
      rw [← integral_indicator hA_m0]; exact integral_mono ((hf_int j).indicator hA_m0) (hf_int j)
        fun ω ↦ by by_cases hω : ω ∈ A <;> simp [hω, hf_nn j ω]) hf_sum_int
  have hfin_le : ∀ m ω, (∑ j ∈ Finset.range m, f j ω) ≤ V ω := fun m ω ↦ by
    by_cases hω : ω ∈ Hk
    · obtain ⟨hτ_ne, hL_ge, _⟩ := hHk_props ω hω
      obtain ⟨hs_pt, hts⟩ := inv_sq_and_fourth_tsum_le (hn0_ge.trans hL_ge) (hU1_bd ω).1 hU2_nn
      let S (j : ℕ) : Set Ω := {ω' | τk ω' ≤ (j : WithTop ℕ)}
      have hf_eq : (fun j : ℕ ↦ f j ω) = fun j ↦ if (τk ω).untopA ≤ j then
          ((j : ℝ) + 1)⁻¹ ^ 2 * U1 ω + ((j : ℝ) + 1)⁻¹ ^ 4 * U2 else 0 := funext fun j ↦ by
        change (Hk ∩ S j).indicator _ ω = _
        by_cases hj : (τk ω).untopA ≤ j
        · have hmem : ω ∈ Hk ∩ S j := ⟨hω, (WithTop.untopA_le_iff hτ_ne).mp hj⟩
          rw [Set.indicator_of_mem hmem, ite_eq_left hj]
        · have hnot : ω ∉ Hk ∩ S j := fun h ↦ hj ((WithTop.untopA_le_iff hτ_ne).mpr h.2)
          rw [Set.indicator_of_notMem hnot, ite_eq_right hj]
      have hV_eq : V ω = U1 ω * ((τk ω).untopA : ℝ)⁻¹ + U2 * ((τk ω).untopA : ℝ)⁻¹ ^ 3 := by
        dsimp only [V]; rw [Set.indicator_of_mem hω, hinv_eq ω hω]
      rw [← hf_eq] at hs_pt hts
      exact (hs_pt.sum_le_tsum (Finset.range m)
        fun j _ ↦ hf_nn j ω).trans (hts.trans_eq hV_eq.symm)
    · have hf0 : ∀ j, f j ω = 0 := fun j ↦
        Set.indicator_of_notMem (fun h ↦ hω h.1 : ω ∉ Hk ∩ {ω' | τk ω' ≤ (j : WithTop ℕ)}) _
      dsimp only [V]; simp only [hf0, Finset.sum_const_zero]; rw [Set.indicator_of_notMem hω]
  refine (hsum_lhs.tsum_le_tsum (hint_dj A hA) hsum_f_A).trans
    (hsum_f_A.tsum_le_of_sum_range_le fun m ↦ ?_)
  rw [← integral_finsetSum _ fun j _ ↦ (hf_int j).integrableOn]
  exact setIntegral_mono_on (integrable_finsetSum _ fun j _ ↦ (hf_int j).integrableOn)
    hV_int.integrableOn hA_m0 fun ω _ ↦ hfin_le m ω

private lemma linear_variance_block_escape_le [IsProbabilityMeasure μ]
    {X d : ℕ → Ω → ℝ} {c_u C_1 C_2 η M δ : ℝ} {n₀ : ℕ} {B₀ : Set Ω}
    (hX_adp : StronglyAdapted ℱ X) (hX_nn : ∀ n ω, 0 ≤ X n ω) (hcu_pos : 0 < c_u)
    (hC1_nn : 0 ≤ C_1) (hC2_nn : 0 ≤ C_2) (hη_pos : 0 < η) (hM_ge : 1 ≤ M) (hn0_ge : 2 ≤ n₀)
    (hrec_d : ∀ j ω, X (j + 1) ω - X j ω = (X (j + 1) ω - X j ω - d j ω) + d j ω)
    (hdrift_ae : ∀ᵐ ω ∂μ, ∀ j ≥ n₀, X j ω < η → 0 ≤ X (j + 1) ω - X j ω - d j ω)
    (hd_md : IsMartingaleDifference d ℱ μ) (hd_L2 : ∀ j, MemLp (d j) 2 μ)
    (hvar_d : ∀ j ≥ n₀, ∀ᵐ ω ∂μ, X j ω < η →
      μ[fun ω' ↦ (d j ω') ^ 2 | ℱ j] ω ≤
        (c_u / ((j : ℝ) + 1)) ^ 2 * (C_1 * X j ω + C_2 * (c_u / ((j : ℝ) + 1)) ^ 2))
    (hB0_meas : MeasurableSet[ℱ n₀] B₀) (hB0_M : ∀ ω ∈ B₀, M ≤ (n₀ : ℝ) * X n₀ ω)
    (hM_δ : 16 * c_u ^ 2 * C_1 / M + 8 * c_u ^ 4 * C_2 / M ^ 2 ≤ δ / 2) :
    μ.real (B₀ ∩ {ω | (∀ n ≥ n₀, X n ω < η) ∧ Tendsto (fun n ↦ X n ω) atTop (𝓝 0)}) ≤
      (δ / 2) * μ.real B₀ := by
  classical
  let : TopologicalSpace ℕ := ⊥; have : DiscreteTopology ℕ := ⟨rfl⟩
  have hX_prog : IsStronglyProgressive ℱ X := hX_adp.isStronglyProgressive_of_discrete
  let σ : Ω → WithTop ℕ := hittingAfter (fun _ ↦ (n₀ : WithTop ℕ)) (fun _ k ↦ {ω | η ≤ X k ω})
  have hσ_st : IsStoppingTime ℱ σ := isStoppingTime_hittingAfter (isStoppingTime_const ℱ n₀)
    fun _ k _ ↦ measurableSet_le measurable_const (hX_adp k).measurable
  let P_up : ℕ → ℕ → Set Ω := fun i k ↦ {ω | min (2 * X i ω) η ≤ X k ω}
  let P_dn : ℕ → ℕ → Set Ω := fun i k ↦ {ω | X k ω ≤ (1 / 2 : ℝ) * X i ω}
  let nextUp (τ : Ω → WithTop ℕ) := hittingAfter τ P_up
  let nextDn (τ : Ω → WithTop ℕ) := hittingAfter τ P_dn
  have hnextUp_st : ∀ τ, IsStoppingTime ℱ τ → IsStoppingTime ℱ (nextUp τ) := fun τ hτ ↦
    isStoppingTime_hittingAfter hτ fun i k hik ↦ measurableSet_le (((measurable_const.mul
      (hX_adp i).measurable).min measurable_const).mono (ℱ.mono hik) le_rfl) (hX_adp k).measurable
  have hnextDn_st : ∀ τ, IsStoppingTime ℱ τ → IsStoppingTime ℱ (nextDn τ) := fun τ hτ ↦
    isStoppingTime_hittingAfter hτ fun i k hik ↦ measurableSet_le (hX_adp k).measurable
      ((measurable_const.mul (hX_adp i).measurable).mono (ℱ.mono hik) le_rfl)
  let τseq : ℕ → Ω → WithTop ℕ :=
    fun m ↦ Nat.rec (fun _ ↦ (n₀ : WithTop ℕ)) (fun _ τ ω ↦ min (nextUp τ ω) (σ ω)) m
  have hτseq_st : ∀ m, IsStoppingTime ℱ (τseq m) := fun m ↦
    Nat.rec (isStoppingTime_const ℱ n₀) (fun _ ih ↦ (hnextUp_st _ ih).min hσ_st) m
  have hτseq_le_σ : ∀ m ω, τseq m ω ≤ σ ω := fun m ω ↦ by
    cases m with | zero => exact le_hittingAfter _ _ _ | succ => exact min_le_right _ _
  have hτseq_mono : ∀ m ω, τseq m ω ≤ τseq (m + 1) ω := fun m ω ↦
    le_min (le_hittingAfter (τseq m) P_up ω) (hτseq_le_σ m ω)
  have hτseq_ge_n0 : ∀ m ω, (n₀ : WithTop ℕ) ≤ τseq m ω := fun m ω ↦
    Nat.rec (fun _ ↦ le_rfl) (fun _ ih _ ↦ (ih _).trans (hτseq_mono _ _)) m ω
  have hτseq_growth : ∀ m ω, τseq m ω < σ ω →
      min ((2 : ℝ) ^ m * X n₀ ω) η ≤ stoppedValue X (τseq m) ω := fun m ↦ by
    induction m with
    | zero => intro ω _; simp [τseq, stoppedValue, show ((n₀ : WithTop ℕ)).untopA = n₀ from rfl]
    | succ m ih =>
      intro ω hlt; have hIH := ih ω ((hτseq_mono m ω).trans_lt hlt)
      have hup_lt : nextUp (τseq m) ω < σ ω := lt_of_not_ge fun hge ↦ hlt.ne (min_eq_right hge)
      change min ((2 : ℝ) ^ (m + 1) * X n₀ ω) η ≤ X (min (nextUp (τseq m) ω) (σ ω)).untopA ω
      rw [min_eq_left hup_lt.le]
      obtain ⟨_, _, hj2⟩ := hittingAfter_mem_of_ne_top (ne_top_of_lt hup_lt)
      refine (le_min ?_ (min_le_right _ _)).trans hj2; dsimp only [stoppedValue] at hIH
      rcases le_total ((2 : ℝ) ^ m * X n₀ ω) η with hle | hge
      · rw [min_eq_left hle] at hIH
        exact (min_le_left _ _).trans (by rw [pow_succ]; nlinarith [hIH])
      · rw [min_eq_right hge] at hIH
        exact (min_le_right _ _).trans (by linarith [hIH, hX_nn (τseq m ω).untopA ω])
  let Bsucc (m : ℕ) : Set Ω := {ω | τseq (m + 1) ω ≤ nextDn (τseq m) ω}
  let Gseq : ℕ → Set Ω := fun m ↦ Nat.rec B₀ (fun j Gj ↦ Gj ∩ Bsucc j) m
  have hGseq_st : ∀ m, MeasurableSet[(hτseq_st m).measurableSpace] (Gseq m) := fun m ↦ by
    induction m with
    | zero => rw [IsStoppingTime.measurableSpace_const ℱ n₀]; exact hB0_meas
    | succ m ih =>
      exact ((hτseq_st m).measurableSpace_mono (hτseq_st (m + 1)) (hτseq_mono m) _ ih).inter
        ((hτseq_st (m + 1)).measurableSet_le_stopping_time (hnextDn_st _ (hτseq_st m)))
  have hGseq_sub : ∀ m, Gseq m ⊆ B₀ := fun m ↦
    Nat.rec Subset.rfl (fun _ ih ↦ Set.inter_subset_left.trans ih) m
  have hstage_drop : ∀ m : ℕ, μ.real (Gseq m \ Gseq (m + 1)) ≤
      (8 * c_u ^ 2 * C_1 / M * (1 / 2 : ℝ) ^ m +
        4 * c_u ^ 4 * C_2 / M ^ 2 * (1 / 4 : ℝ) ^ m) * μ.real B₀ := fun m ↦ by
    let τm := τseq m; let τm1 := τseq (m + 1); let nextDnm := nextDn τm; let Gm := Gseq m
    have hτm_st := hτseq_st m; have hτm1_st := hτseq_st (m + 1); have hdn_st := hnextDn_st _ hτm_st
    have hXτ_sm : StronglyMeasurable[hτm_st.measurableSpace] (stoppedValue X τm) :=
      (measurable_stoppedValue hX_prog hτm_st).stronglyMeasurable
    let Hm : Set Ω := Gm ∩ {ω | τm ω < σ ω} ∩ {ω | stoppedValue X τm ω < η}
    have hHm_st : MeasurableSet[hτm_st.measurableSpace] Hm :=
      ((hGseq_st m).inter ((show {ω | τm ω < σ ω} = {ω | σ ω ≤ τm ω}ᶜ by ext; simp [not_le]) ▸
        (hσ_st.measurableSet_stopping_time_le hτm_st).compl)).inter
        (measurableSet_lt (measurable_stoppedValue hX_prog hτm_st) measurable_const)
    have hHm_m0 : MeasurableSet Hm := hτm_st.measurableSpace_le _ hHm_st
    let T_H : Ω → WithTop ℕ := Hm.piecewise (fun ω ↦ min (τm1 ω) (nextDnm ω)) τm
    have hT_H_st : IsStoppingTime ℱ T_H := isStoppingTime_piecewise_hitting hτm_st
      (hτm1_st.min hdn_st) (fun ω ↦ le_min (hτseq_mono m ω) (le_hittingAfter τm P_dn ω)) hHm_st
    have hτ_le_TH : τm ≤ T_H := fun ω ↦ by
      dsimp only [T_H, Set.piecewise]; split_ifs
      · exact le_min (hτseq_mono m ω) (le_hittingAfter τm P_dn ω)
      · exact le_rfl
    have hHm_props : ∀ ω ∈ Hm, τm ω ≠ ⊤ ∧ n₀ ≤ (τm ω).untopA ∧ stoppedValue X τm ω < η :=
      fun ω hω ↦ ⟨ne_top_of_lt hω.1.2,
        (WithTop.le_untopA_iff (ne_top_of_lt hω.1.2)).mpr (hτseq_ge_n0 m ω), hω.2⟩
    have hinter_props : ∀ (j : ℕ) ω, τm ω ≤ (j : WithTop ℕ) ∧ (j : WithTop ℕ) < T_H ω →
        ω ∈ Hm ∧ n₀ ≤ j ∧ X j ω < min (2 * stoppedValue X τm ω) η := fun j ω ⟨hj1, hj2⟩ ↦ by
      have hωH : ω ∈ Hm := by
        by_contra hnot; simp only [T_H, Set.piecewise, hnot, ↓reduceIte] at hj2
        exact not_lt_of_ge hj1 hj2
      simp only [T_H, Set.piecewise, hωH, ↓reduceIte] at hj2
      exact ⟨hωH, WithTop.coe_le_coe.mp ((hτseq_ge_n0 m ω).trans hj1),
        not_le.mp (notMem_of_lt_hittingAfter (P := P_up) hj1
          ((hj2.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)))⟩
    obtain ⟨ΔM, invτ, hΔM_L2, hΔM_eq, hΔM_zero, hinv_eq, hinv_bd, hΔM_sq_le⟩ :=
      stage_condExp_var_le hX_adp hX_nn hcu_pos hC1_nn hC2_nn hη_pos hn0_ge hd_md hd_L2
        hvar_d hτm_st hT_H_st hτ_le_TH hHm_st hHm_props hinter_props
    let B_H : Set Ω := Bsucc m ∪ Hmᶜ
    have hBH_m0 : MeasurableSet B_H := (hτm1_st.measurableSpace_le _
      (hτm1_st.measurableSet_le_stopping_time hdn_st)).union hHm_m0.compl
    let bm : Ω → ℝ := Hm.indicator fun ω ↦ (1 / 2 : ℝ) * stoppedValue X τm ω
    have hbm_meas : StronglyMeasurable[hτm_st.measurableSpace] bm :=
      (stronglyMeasurable_const.mul hXτ_sm).indicator hHm_st
    have hbm_nn : 0 ≤ᵐ[μ] bm := ae_of_all _ fun ω ↦ by
      dsimp only [bm, stoppedValue]
      by_cases hω : ω ∈ Hm
      · rw [Set.indicator_of_mem hω]; exact mul_nonneg (by norm_num) (hX_nn _ ω)
      · rw [Set.indicator_of_notMem hω]; exact le_rfl
    have hΔM_le_neg : ∀ᵐ ω ∂μ, ω ∈ B_Hᶜ → ΔM ω ≤ -bm ω := by
      filter_upwards [hΔM_eq, hdrift_ae] with ω hΔM_ω hd_ω hω_compl
      have hωH : ω ∈ Hm := by by_contra hnot; exact hω_compl (Or.inr hnot)
      have hdn_lt : nextDnm ω < τm1 ω := not_le.mp fun hB ↦ hω_compl (Or.inl hB)
      have hTH_eq : T_H ω = nextDnm ω := by
        dsimp only [T_H]; rw [Set.piecewise, ite_eq_left hωH, min_eq_right hdn_lt.le]
      have hTH_ne : T_H ω ≠ ⊤ := hTH_eq ▸ ne_top_of_lt hdn_lt
      have hk_ne : τm ω ≠ ⊤ := (hHm_props ω hωH).1
      have hle_untop : (τm ω).untopA ≤ (T_H ω).untopA := (WithTop.untopA_le_iff hk_ne).mpr
        ((hτ_le_TH ω).trans_eq (((WithTop.le_untopA_iff hTH_ne).mp le_rfl).antisymm
          ((WithTop.untopA_le_iff hTH_ne).mp le_rfl)).symm)
      have htele_X : X (T_H ω).untopA ω - X (τm ω).untopA ω =
          ∑ j ∈ Finset.Ico (τm ω).untopA (T_H ω).untopA,
            ((X (j + 1) ω - X j ω - d j ω) + d j ω) := by
        refine .trans ?_ (Finset.sum_congr rfl fun j _ ↦ hrec_d j ω)
        rw [Finset.sum_Ico_eq_sum_range]
        have hsub := Finset.sum_range_sub (fun i ↦ X ((τm ω).untopA + i) ω)
          ((T_H ω).untopA - (τm ω).untopA)
        rw [Nat.add_zero, Nat.add_sub_of_le hle_untop] at hsub
        exact (Finset.sum_congr rfl fun i _ ↦ by rw [Nat.add_assoc]).trans hsub |>.symm
      have hdrift_ge0 : ∀ j ∈ Finset.Ico (τm ω).untopA (T_H ω).untopA,
          0 ≤ X (j + 1) ω - X j ω - d j ω := fun j hj ↦ by
        obtain ⟨_, hnj, hXj_lt⟩ := hinter_props j ω
          ⟨(WithTop.untopA_le_iff hk_ne).mp (Finset.mem_Ico.mp hj).1,
            (WithTop.lt_untopA_iff hTH_ne).mp (Finset.mem_Ico.mp hj).2⟩
        exact hd_ω j hnj (hXj_lt.trans_le (min_le_right _ _))
      have hX_ge_ΔM : ΔM ω ≤ X (T_H ω).untopA ω - X (τm ω).untopA ω := by
        rw [htele_X, hΔM_ω hTH_ne, Finset.sum_add_distrib]
        linarith [Finset.sum_nonneg hdrift_ge0]
      have hX_TH_le : X (T_H ω).untopA ω ≤ (1 / 2 : ℝ) * X (τm ω).untopA ω :=
        hTH_eq ▸ (hittingAfter_mem_of_ne_top (ne_top_of_lt hdn_lt)).2.2
      dsimp only [bm]; rw [Set.indicator_of_mem hωH, stoppedValue]; linarith
    have hcant := condExp_cantelli_escape_ge_of_pos hτm_st.measurableSpace_le
      hΔM_L2 hΔM_zero hbm_meas hbm_nn hBH_m0 hΔM_le_neg
    have hIBc_int : Integrable (B_Hᶜ.indicator (1 : Ω → ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator hBH_m0.compl
    have hp_sum : μ[B_H.indicator (1 : Ω → ℝ) | hτm_st.measurableSpace] +
        μ[B_Hᶜ.indicator (1 : Ω → ℝ) | hτm_st.measurableSpace] =ᵐ[μ] 1 := by
      refine (condExp_add ((integrable_const (1 : ℝ)).indicator hBH_m0) hIBc_int _).symm.trans ?_
      rw [show (B_H.indicator fun _ ↦ (1 : ℝ)) + B_Hᶜ.indicator (1 : Ω → ℝ) = 1 from
        Set.indicator_self_add_compl B_H 1]
      exact EventuallyEq.of_eq (condExp_const hτm_st.measurableSpace_le (1 : ℝ))
    let c_stage : ℝ :=
      8 * c_u ^ 2 * C_1 / M * (1 / 2 : ℝ) ^ m + 4 * c_u ^ 4 * C_2 / M ^ 2 * (1 / 4 : ℝ) ^ m
    have hcond_Bc_le : ∀ᵐ ω ∂μ, ω ∈ Hm →
        μ[B_Hᶜ.indicator (1 : Ω → ℝ) | hτm_st.measurableSpace] ω ≤ c_stage := by
      filter_upwards [hcant, hΔM_sq_le, hp_sum] with ω hc hv hps hωH
      simp only [Pi.add_apply, Pi.one_apply] at hps
      have h2m_le : (2 : ℝ) ^ m * X n₀ ω ≤ stoppedValue X τm ω := by
        have hg := hτseq_growth m ω hωH.1.2
        rcases le_total ((2 : ℝ) ^ m * X n₀ ω) η with hle | hge
        · rwa [min_eq_left hle] at hg
        · rw [min_eq_right hge] at hg; exact absurd hωH.2 (not_lt_of_ge hg)
      have hprod_ge : (2 : ℝ) ^ m * M ≤ ((τm ω).untopA : ℝ) * stoppedValue X τm ω := calc
        (2 : ℝ) ^ m * M ≤ (2 : ℝ) ^ m * ((n₀ : ℝ) * X n₀ ω) :=
          mul_le_mul_of_nonneg_left (hB0_M ω (hGseq_sub m hωH.1.1)) (by positivity)
        _ = (n₀ : ℝ) * ((2 : ℝ) ^ m * X n₀ ω) := by ring
        _ ≤ ((τm ω).untopA : ℝ) * stoppedValue X τm ω :=
          mul_le_mul (Nat.cast_le.mpr (hHm_props ω hωH).2.1) h2m_le
            (by have := hX_nn n₀ ω; positivity) (Nat.cast_nonneg _)
      have hXτ_pos : 0 < stoppedValue X τm ω := pos_of_mul_pos_right
        ((by positivity : 0 < (2 : ℝ) ^ m * M).trans_le hprod_ge) (by positivity)
      have hbm_pos : 0 < bm ω := by dsimp only [bm]; rw [Set.indicator_of_mem hωH]; positivity
      have hratio1 : invτ ω / stoppedValue X τm ω ≤ ((2 : ℝ) ^ m * M)⁻¹ := by
        rw [hinv_eq ω hωH, div_eq_mul_inv, ← mul_inv]; exact inv_anti₀ (by positivity) hprod_ge
      have hratio2 : invτ ω ^ 3 / stoppedValue X τm ω ^ 2 ≤ ((2 : ℝ) ^ m * M)⁻¹ ^ 2 :=
        (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (invτ ω), (hinv_bd ω).2])
          (sq_nonneg _)).trans ((div_pow _ _ 2).symm.trans_le
            (pow_le_pow_left₀ (div_nonneg (hinv_bd ω).1 hXτ_pos.le) hratio1 2))
      have hdiv_eq : (2 * c_u ^ 2 * C_1 * stoppedValue X τm ω * invτ ω +
          c_u ^ 4 * C_2 * invτ ω ^ 3) / ((1 / 2 : ℝ) * stoppedValue X τm ω) ^ 2 =
          8 * c_u ^ 2 * C_1 * (invτ ω / stoppedValue X τm ω) +
            4 * c_u ^ 4 * C_2 * (invτ ω ^ 3 / stoppedValue X τm ω ^ 2) := by
        field_simp [hXτ_pos.ne']; ring
      have hc_eq : 8 * c_u ^ 2 * C_1 * ((2 : ℝ) ^ m * M)⁻¹ +
          4 * c_u ^ 4 * C_2 * ((2 : ℝ) ^ m * M)⁻¹ ^ 2 = c_stage := by
        have h2m : (((2 : ℝ) ^ m)⁻¹) ^ 2 = (1 / 4 : ℝ) ^ m := by
          rw [← inv_pow, ← pow_mul, mul_comm m 2, pow_mul, inv_pow, ← one_div]; norm_num
        have h12 : ((2 : ℝ) ^ m)⁻¹ = (1 / 2 : ℝ) ^ m := by rw [one_div, inv_pow]
        dsimp only [c_stage]; rw [mul_inv, mul_pow, h2m, h12]; ring
      have hbound := hc_eq ▸ add_le_add (mul_le_mul_of_nonneg_left hratio1 (by positivity))
        (mul_le_mul_of_nonneg_left hratio2 (by positivity))
      have hq_le := (hc hbm_pos).2; have hv_le := div_le_div_of_nonneg_right hv (sq_nonneg (bm ω))
      have hbm_val : bm ω = (1 / 2 : ℝ) * stoppedValue X τm ω := by
        dsimp only [bm]; rw [Set.indicator_of_mem hωH]
      rw [hbm_val] at hq_le hv_le
      change _ ≤ (Hm.indicator fun ω' ↦ 2 * c_u ^ 2 * C_1 * stoppedValue X τm ω' * invτ ω' +
        c_u ^ 4 * C_2 * invτ ω' ^ 3) ω / _ at hv_le
      rw [Set.indicator_of_mem hωH] at hv_le; linarith
    have hdiff_sub : Gm \ (Gm ∩ Bsucc m) ⊆ Hm ∩ B_Hᶜ := fun ω ⟨hGm, hnot⟩ ↦ by
      have hdn_lt : nextDnm ω < τm1 ω := not_le.mp fun hB ↦ hnot ⟨hGm, hB⟩
      have hlt_σ : τm ω < σ ω :=
        (le_hittingAfter τm P_dn ω).trans_lt (hdn_lt.trans_le (hτseq_le_σ (m + 1) ω))
      have hωH : ω ∈ Hm := ⟨⟨hGm, hlt_σ⟩, by
        by_contra hge_η; have hm_ne := ne_top_of_lt hlt_σ
        have hm_eq : ((τm ω).untopA : WithTop ℕ) = τm ω :=
          ((WithTop.le_untopA_iff hm_ne).mp le_rfl).antisymm
            ((WithTop.untopA_le_iff hm_ne).mp le_rfl)
        have hX_ge : η ≤ X (τm ω).untopA ω := not_lt.mp hge_η
        have hmem_Pup : ω ∈ P_up (τm ω).untopA (τm ω).untopA :=
          (min_le_right (2 * X (τm ω).untopA ω) η).trans hX_ge
        exact notMem_of_lt_hittingAfter (P := P_up) hm_eq.ge (hm_eq.symm ▸
          (le_hittingAfter τm P_dn ω).trans_lt (hdn_lt.trans_le (min_le_left _ _)))
          hmem_Pup⟩
      exact ⟨hωH, fun h3 ↦ h3.elim (fun hB ↦ hnot ⟨hGm, hB⟩) (fun h4 ↦ h4 hωH)⟩
    have hmeas_int : μ.real (Hm ∩ B_Hᶜ) = ∫ ω in Hm, B_Hᶜ.indicator (1 : Ω → ℝ) ω ∂μ := by
      rw [← integral_indicator hHm_m0, show Hm.indicator (B_Hᶜ.indicator (1 : Ω → ℝ)) =
        (Hm ∩ B_Hᶜ).indicator (fun _ ↦ (1 : ℝ)) by
          ext ω; by_cases h1 : ω ∈ Hm <;> by_cases h2 : ω ∈ B_Hᶜ <;> simp [h1, h2],
        integral_indicator (hHm_m0.inter hBH_m0.compl), setIntegral_one_eq_measureReal]
    calc μ.real (Gseq m \ Gseq (m + 1)) ≤ μ.real (Hm ∩ B_Hᶜ) := measureReal_mono hdiff_sub
      _ = ∫ ω in Hm, μ[B_Hᶜ.indicator (1 : Ω → ℝ) | hτm_st.measurableSpace] ω ∂μ := by
          rw [hmeas_int, ← setIntegral_condExp hτm_st.measurableSpace_le hIBc_int hHm_st]
      _ ≤ ∫ _ in Hm, c_stage ∂μ := by
          rw [← integral_indicator hHm_m0, ← integral_indicator hHm_m0]
          refine integral_mono_ae (integrable_condExp.indicator hHm_m0)
            ((integrable_const _).indicator hHm_m0) ?_
          filter_upwards [hcond_Bc_le] with ω hω; by_cases hH : ω ∈ Hm <;> simp [hH, hω]
      _ ≤ c_stage * μ.real B₀ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left
            (measureReal_mono ((Set.inter_subset_left.trans Set.inter_subset_left).trans
              (hGseq_sub m))) (by positivity)
  have hinter_empty : (⋂ m : ℕ, Gseq m) ∩
      {ω | (∀ n ≥ n₀, X n ω < η) ∧ Tendsto (fun n ↦ X n ω) atTop (𝓝 0)} = ∅ := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hinter hX_lt hX_zero
    have hXn0_pos : 0 < X n₀ ω := pos_of_mul_pos_right
      (by linarith [hB0_M ω (Set.mem_iInter.mp (by simpa using hinter) 0)])
      (by exact_mod_cast (by omega : 0 < n₀) : (0 : ℝ) < (n₀ : ℝ)).le
    have hσ_top : σ ω = ⊤ := by
      by_contra hne; obtain ⟨_, hk_ge, hk_mem⟩ := hittingAfter_mem_of_ne_top hne
      exact absurd (hX_lt _ hk_ge) (not_lt_of_ge hk_mem)
    rcases Classical.em (∃ m : ℕ, τseq m ω = ⊤) with hex_top | hnot_ex
    · let dec_top : DecidablePred (fun m : ℕ ↦ τseq m ω = ⊤) := Classical.decPred _
      let k₀ := @Nat.find _ dec_top hex_top
      have hk₀_top : τseq k₀ ω = ⊤ := @Nat.find_spec _ dec_top hex_top
      have hk₀_pos : 0 < k₀ := by
        by_contra h0; exact WithTop.coe_ne_top
          ((show τseq 0 ω = (n₀ : WithTop ℕ) from rfl).symm.trans
            ((show k₀ = 0 by omega) ▸ hk₀_top))
      have hm_ne : τseq (k₀ - 1) ω ≠ ⊤ := @Nat.find_min _ dec_top hex_top _ (by omega)
      have hdn_top : nextDn (τseq (k₀ - 1)) ω = ⊤ := top_unique
        (((show k₀ - 1 + 1 = k₀ by omega) ▸ hk₀_top) ▸ (hinter (k₀ - 1 + 1)).2)
      have hXτ_pos : 0 < X (τseq (k₀ - 1) ω).untopA ω := (lt_min (by positivity) hη_pos).trans_le
        (hτseq_growth (k₀ - 1) ω (hσ_top ▸ lt_top_iff_ne_top.mpr hm_ne))
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hX_zero.eventually (Iio_mem_nhds
        (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * X (τseq (k₀ - 1) ω).untopA ω)))
      refine notMem_of_lt_hittingAfter (P := P_dn)
        ((WithTop.untopA_le_iff hm_ne).mp (le_max_right N₂ _)) ?_ (hN₂ _ (le_max_left _ _)).le
      change ((max N₂ (τseq (k₀ - 1) ω).untopA : ℕ) : WithTop ℕ) < nextDn (τseq (k₀ - 1)) ω
      rw [hdn_top]; exact WithTop.coe_lt_top _
    · have hall_fin : ∀ m : ℕ, τseq m ω ≠ ⊤ := fun m hm ↦ hnot_ex ⟨m, hm⟩
      obtain ⟨M', hM'⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
        (by norm_num : (1 : ℝ) < 2)).eventually_gt_atTop (η / X n₀ ω)).exists
      have hg := hτseq_growth M' ω (hσ_top ▸ lt_top_iff_ne_top.mpr (hall_fin M'))
      rw [min_eq_right ((div_lt_iff₀ hXn0_pos).mp hM').le] at hg
      exact not_lt_of_ge hg
        (hX_lt _ ((WithTop.le_untopA_iff (hall_fin M')).mpr (hτseq_ge_n0 M' ω)))
  have hB0_decomp : ∀ m : ℕ, μ.real (B₀ \ Gseq m) ≤
      ((∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k) * (8 * c_u ^ 2 * C_1 / M) +
        (∑ k ∈ Finset.range m, (1 / 4 : ℝ) ^ k) * (4 * c_u ^ 4 * C_2 / M ^ 2)) *
        μ.real B₀ := fun m ↦ by
    induction m with
    | zero => simp [Gseq]
    | succ m ih =>
      have hsub : B₀ \ Gseq (m + 1) ⊆ (B₀ \ Gseq m) ∪ (Gseq m \ Gseq (m + 1)) := fun ω ⟨h0, h1⟩ ↦
        by_cases (fun hm : ω ∈ Gseq m ↦ Or.inr ⟨hm, h1⟩) (fun hm ↦ Or.inl ⟨h0, hm⟩)
      exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans ((add_le_add ih
        (hstage_drop m)).trans_eq (by rw [Finset.sum_range_succ, Finset.sum_range_succ]; ring))
  have hgeom_le : ∀ {r : ℝ}, 0 ≤ r → r < 1 → ∀ m : ℕ, ∑ k ∈ Finset.range m, r ^ k ≤ (1 - r)⁻¹ :=
    fun {r} hr0 hr1 m ↦ ((le_div_iff₀ (sub_pos.mpr hr1)).mpr
      (by linarith [geom_sum_mul r m, pow_nonneg hr0 m])).trans_eq (one_div _)
  have hlim_diff : Tendsto (fun m : ℕ ↦ μ.real (B₀ \ Gseq m)) atTop
      (𝓝 (μ.real (B₀ \ ⋂ k : ℕ, Gseq k))) := by
    rw [show B₀ \ ⋂ k : ℕ, Gseq k = ⋃ m : ℕ, B₀ \ Gseq m by
      ext ω; simp [Set.mem_sdiff, Set.mem_iInter, not_forall]]
    exact tendsto_measureReal_iUnion fun m n hmn ω ⟨h0, hm⟩ ↦ ⟨h0, fun hn ↦
      hm ((antitone_nat_of_succ_le (f := Gseq) fun _ ↦ Set.inter_subset_left) hmn hn)⟩
  have hdiff_inter_le : μ.real (B₀ \ ⋂ k : ℕ, Gseq k) ≤ (δ / 2) * μ.real B₀ := by
    refine le_of_tendsto hlim_diff (Eventually.of_forall fun m ↦ (hB0_decomp m).trans ?_)
    have h1 := mul_le_mul_of_nonneg_right ((hgeom_le (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num) m).trans (by norm_num : (1 - (1 / 2 : ℝ))⁻¹ ≤ 2))
      (by positivity : 0 ≤ 8 * c_u ^ 2 * C_1 / M)
    have h2 := mul_le_mul_of_nonneg_right ((hgeom_le (r := (1 / 4 : ℝ)) (by norm_num)
      (by norm_num) m).trans (by norm_num : (1 - (1 / 4 : ℝ))⁻¹ ≤ 2))
      (by positivity : 0 ≤ 4 * c_u ^ 4 * C_2 / M ^ 2)
    exact mul_le_mul_of_nonneg_right (by linarith [hM_δ,
      show 2 * (8 * c_u ^ 2 * C_1 / M) + 2 * (4 * c_u ^ 4 * C_2 / M ^ 2) =
        16 * c_u ^ 2 * C_1 / M + 8 * c_u ^ 4 * C_2 / M ^ 2 by ring]) measureReal_nonneg
  have hsub : B₀ ∩ {ω | (∀ n ≥ n₀, X n ω < η) ∧ Tendsto (fun n ↦ X n ω) atTop (𝓝 0)} ⊆
      B₀ \ ⋂ k : ℕ, Gseq k := fun ω ⟨hB0, hrest⟩ ↦ ⟨hB0, fun hinter ↦ by
    have hmem : ω ∈ (⋂ m : ℕ, Gseq m) ∩
        {ω' | (∀ n ≥ n₀, X n ω' < η) ∧ Tendsto (fun n ↦ X n ω') atTop (𝓝 0)} := ⟨hinter, hrest⟩
    rw [hinter_empty] at hmem; exact hmem⟩
  exact (measureReal_mono hsub).trans hdiff_inter_le

/-- **Quadratic-Excitation Linear-Variance Trap-Escape Theorem**: let `X : ℕ → Ω → ℝ` be
strongly adapted to `(ℱ, μ)` on a probability space with `X n ω ≥ 0`, `X n ∈ L²(μ)`, and let
`γ : ℕ → Ω → ℝ` satisfy `c_l / (n + 1) ≤ γ n ω ≤ c_u / (n + 1)` (`0 < c_l, c_u`). Suppose there
exist `c_1, C_1, C_2 ≥ 0` and `c_0, η > 0` such that eventually, whenever `X n ω < η`,
`c_1 * γ n ω * X n ω + c_0 * (γ n ω)² ≤ μ[X (n + 1) - X n | ℱ n] ω` and
`μ[(X (n + 1) - X n)² | ℱ n] ω ≤ (γ n ω)² * (C_1 * X n ω + C_2 * (γ n ω)²)`.
Then `μ {ω | Tendsto (fun n ↦ X n ω) atTop (𝓝 0)} = 0`. -/
theorem trap_escape_of_quadratic_excitation_and_linear_variance
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {X γ : ℕ → Ω → ℝ} {c_l c_u c_1 c_0 C_1 C_2 η : ℝ}
    (hX_adp : StronglyAdapted ℱ X)
    (hX_nn : ∀ n ω, 0 ≤ X n ω) (hX_L2 : ∀ n, MemLp (X n) 2 μ)
    (hcl_pos : 0 < c_l) (hcu_pos : 0 < c_u) (hc1_nn : 0 ≤ c_1) (hc0_pos : 0 < c_0)
    (hC1_nn : 0 ≤ C_1) (hC2_nn : 0 ≤ C_2) (hη_pos : 0 < η)
    (hγ_bounds : ∀ n : ℕ, ∀ ω, c_l / ((n : ℝ) + 1) ≤ γ n ω ∧ γ n ω ≤ c_u / ((n : ℝ) + 1))
    (hdrift : ∃ N_0 : ℕ, ∀ n ≥ N_0, ∀ᵐ ω ∂μ, X n ω < η →
      c_1 * γ n ω * X n ω + c_0 * (γ n ω) ^ 2 ≤ μ[fun ω' ↦ X (n + 1) ω' - X n ω' | ℱ n] ω)
    (hvar : ∃ N_0 : ℕ, ∀ n ≥ N_0, ∀ᵐ ω ∂μ, X n ω < η →
      μ[fun ω' ↦ (X (n + 1) ω' - X n ω') ^ 2 | ℱ n] ω ≤
        (γ n ω) ^ 2 * (C_1 * X n ω + C_2 * (γ n ω) ^ 2)) :
    μ {ω | Tendsto (fun n ↦ X n ω) atTop (𝓝 0)} = 0 := by
  classical
  obtain ⟨N_d, hdrift'⟩ := hdrift; obtain ⟨N_v, hvar'⟩ := hvar
  let N₀ : ℕ := max N_d (max N_v 2)
  have hNd : N_d ≤ N₀ := le_max_left _ _
  have hNv : N_v ≤ N₀ := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : 2 ≤ N₀ := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨_, d, hrec_d, hd_md, hd_L2, hdrift_ae, hvar_d⟩ := doob_decomp_of_quadratic_excitation
    (N₀ := N₀) hX_adp hX_nn hX_L2 hcl_pos hc1_nn hc0_pos hC1_nn hC2_nn hγ_bounds
    (fun n hn ↦ hdrift' n (hNd.trans hn)) (fun n hn ↦ hvar' n (hNv.trans hn))
  have hEN_null : ∀ N : ℕ, N₀ ≤ N →
      μ ({ω | ∀ n ≥ N, X n ω < η} ∩ {ω | Tendsto (fun n ↦ X n ω) atTop (𝓝 0)}) = 0 := by
    intro N hN; let E_N : Set Ω := {ω | ∀ n ≥ N, X n ω < η}
    have h_prod_inf := ae_tendsto_mul_atTop_of_eventually_lt (N₀ := N₀) (N := N) hX_adp hX_nn
      hX_L2 hcl_pos hcu_pos hc1_nn hc0_pos hC1_nn hC2_nn hη_pos hγ_bounds
      (fun n hn ↦ hdrift' n (hNd.trans hn)) (fun n hn ↦ hvar' n (hNv.trans hn)) hN
    suffices hreal : ∀ δ > 0, μ.real (E_N ∩ {ω | Tendsto (fun n ↦ X n ω) atTop (𝓝 0)}) ≤ δ from
      (measureReal_eq_zero_iff (h := measure_ne_top μ _)).mp (le_antisymm
        (le_of_forall_pos_le_add fun ε hε ↦ by simpa using hreal ε hε) measureReal_nonneg)
    intro δ hδ
    let M : ℝ := max 1 (max (64 * c_u ^ 2 * C_1 / δ) (32 * c_u ^ 4 * C_2 / δ + 1))
    have hM_ge : 1 ≤ M := le_max_left _ _; have hM_pos : 0 < M := by linarith
    have hM_δ : 16 * c_u ^ 2 * C_1 / M + 8 * c_u ^ 4 * C_2 / M ^ 2 ≤ δ / 2 := by
      have hm1 : 64 * c_u ^ 2 * C_1 ≤ M * δ :=
        (div_le_iff₀ hδ).mp ((le_max_left (64 * c_u ^ 2 * C_1 / δ) _).trans
          (le_max_right (1 : ℝ) _))
      have hm2 : 32 * c_u ^ 4 * C_2 ≤ M * δ := (div_le_iff₀ hδ).mp
        ((le_add_of_nonneg_right zero_le_one).trans
          ((le_max_right (64 * c_u ^ 2 * C_1 / δ) _).trans (le_max_right (1 : ℝ) _)))
      have ht1 : 16 * c_u ^ 2 * C_1 / M ≤ δ / 4 := (div_le_iff₀ hM_pos).mpr (by linarith)
      have ht2 : 8 * c_u ^ 4 * C_2 / M ^ 2 ≤ δ / 4 :=
        (div_le_div_of_nonneg_left (by positivity) hM_pos (by nlinarith)).trans
          ((div_le_iff₀ hM_pos).mpr (by linarith))
      linarith
    let Sj (j : ℕ) : Set Ω := {ω | M ≤ ((N + j : ℕ) : ℝ) * X (N + j) ω ∧ X (N + j) ω < η}
    have hSj_meas : ∀ j, MeasurableSet[ℱ (N + j)] (Sj j) := fun j ↦
      (measurableSet_le measurable_const (measurable_const.mul (hX_adp _).measurable)).inter
        (measurableSet_lt (hX_adp _).measurable measurable_const)
    let Bj (j : ℕ) : Set Ω := Sj j ∩ ⋂ l ∈ Finset.range j, (Sj l)ᶜ
    have hBj_meas : ∀ j, MeasurableSet[ℱ (N + j)] (Bj j) := fun j ↦
      (hSj_meas j).inter (Finset.measurableSet_biInter _ fun l hl ↦
        (ℱ.mono (Nat.add_le_add_left (Finset.mem_range.mp hl).le N) _ (hSj_meas l)).compl)
    have hBj_m0 : ∀ j, MeasurableSet (Bj j) := fun j ↦ ℱ.le (N + j) _ (hBj_meas j)
    have hBj_disj : Pairwise (Function.onFun Disjoint Bj) := fun i j hij ↦
      Set.disjoint_left.mpr fun _ hi hj ↦ hij.lt_or_gt.elim
        (fun h ↦ (Set.mem_iInter₂.mp hj.2 i (mem_range.mpr h)) hi.1)
        (fun h ↦ (Set.mem_iInter₂.mp hi.2 j (mem_range.mpr h)) hj.1)
    let T0 : Set Ω := E_N ∩ {ω | Tendsto (fun n ↦ X n ω) atTop (𝓝 0)}
    have hT0_m0 : MeasurableSet T0 :=
      ((show E_N = ⋂ k : ℕ, {ω | X (N + k) ω < η} by
        ext ω; simp only [E_N, Set.mem_ofPred_eq, Set.mem_iInter]
        exact ⟨fun h k ↦ h _ (Nat.le_add_right N k), fun h n hn ↦ by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; exact h k⟩) ▸ MeasurableSet.iInter fun k ↦
        ℱ.le _ _ (measurableSet_lt (hX_adp _).measurable measurable_const)).inter
        (measurableSet_tendsto (𝓝 (0 : ℝ)) fun n ↦ ((hX_adp n).mono (ℱ.le n)).measurable)
    have hBj_esc : ∀ j : ℕ, μ.real (Bj j ∩ T0) ≤ (δ / 2) * μ.real (Bj j) := fun j ↦ by
      have hsub_j : Bj j ∩ T0 ⊆ Bj j ∩ {ω | (∀ n ≥ N + j, X n ω < η) ∧
          Tendsto (fun n ↦ X n ω) atTop (𝓝 0)} :=
        fun ω ⟨hB, hT⟩ ↦ ⟨hB, fun n hn ↦ hT.1 n ((Nat.le_add_right N j).trans hn), hT.2⟩
      exact (measureReal_mono hsub_j).trans
        (linear_variance_block_escape_le hX_adp hX_nn hcu_pos hC1_nn hC2_nn hη_pos hM_ge
          (h2.trans (hN.trans (Nat.le_add_right N j))) (fun _ _ ↦ by ring)
          (hdrift_ae.mono fun ω hω n hn hXlt ↦ by
            rw [hrec_d n ω, add_sub_cancel_right]
            exact hω n ((hN.trans (Nat.le_add_right N j)).trans hn) hXlt)
          hd_md hd_L2 (fun n hn ↦ hvar_d n ((hN.trans (Nat.le_add_right N j)).trans hn))
          (hBj_meas j) (fun ω hω ↦ hω.1.1) hM_δ)
    have hfin_union : ∀ m : ℕ, μ.real ((⋃ j ∈ Finset.range m, Bj j) ∩ T0) ≤ δ / 2 := fun m ↦ by
      rw [show (⋃ j ∈ Finset.range m, Bj j) ∩ T0 = ⋃ j ∈ Finset.range m, (Bj j ∩ T0) by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_range, exists_and_right],
        measureReal_biUnion_finset (fun i _ j _ hij ↦
          (hBj_disj hij).mono Set.inter_subset_left Set.inter_subset_left)
          (fun j _ ↦ (hBj_m0 j).inter hT0_m0)]
      refine (Finset.sum_le_sum fun j _ ↦ hBj_esc j).trans ?_
      rw [← Finset.mul_sum, ← measureReal_biUnion_finset
        (fun i _ j _ hij ↦ hBj_disj hij) (fun j _ ↦ hBj_m0 j)]
      exact mul_le_of_le_one_right (by positivity)
        ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
    have hlim_u : Tendsto (fun m : ℕ ↦ μ.real ((⋃ j ∈ Finset.range m, Bj j) ∩ T0)) atTop
        (𝓝 (μ.real ((⋃ j : ℕ, Bj j) ∩ T0))) := by
      rw [show (⋃ j : ℕ, Bj j) ∩ T0 = ⋃ m : ℕ, (⋃ j ∈ Finset.range m, Bj j) ∩ T0 by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_range]
        exact ⟨fun ⟨⟨j, hj⟩, hT⟩ ↦ ⟨j + 1, ⟨j, Nat.lt_succ_self j, hj⟩, hT⟩,
          fun ⟨_, ⟨j, _, hj⟩, hT⟩ ↦ ⟨⟨j, hj⟩, hT⟩⟩]
      refine tendsto_measureReal_iUnion (μ := μ) fun m n hmn ω ⟨h1, h2⟩ ↦ ?_
      obtain ⟨j, hj, hωj⟩ := Set.mem_iUnion₂.mp h1
      exact ⟨Set.mem_iUnion₂.mpr
        ⟨j, Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans_le hmn), hωj⟩, h2⟩
    let Z_bad : Set Ω := {ω | ¬ (ω ∈ E_N → Tendsto (fun n : ℕ ↦ (n : ℝ) * X n ω) atTop atTop)}
    have hZ_real : μ.real Z_bad = 0 := by
      simp [Measure.real, show μ Z_bad = 0 by rwa [ae_iff] at h_prod_inf]
    have hsplit : T0 ⊆ ((⋃ j : ℕ, Bj j) ∩ T0) ∪ Z_bad := fun ω hT ↦ by
      by_cases hZ : ω ∈ Z_bad; · exact Or.inr hZ
      obtain ⟨N', hN'⟩ := eventually_atTop.mp (((not_not.mp hZ) hT.1).eventually_ge_atTop M)
      have hex : ∃ j : ℕ, ω ∈ Sj j := ⟨max N N' - N, by
        dsimp only [Sj]; rw [Nat.add_sub_of_le (le_max_left _ _)]
        exact ⟨hN' _ (le_max_right _ _), hT.1 _ (le_max_left _ _)⟩⟩
      exact Or.inl ⟨Set.mem_iUnion.mpr ⟨Nat.find hex, Nat.find_spec hex,
        Set.mem_iInter₂.mpr fun l hl ↦ Nat.find_min hex (Finset.mem_range.mp hl)⟩, hT⟩
    exact ((measureReal_mono hsplit).trans (measureReal_union_le _ _)).trans
      ((add_le_add (le_of_tendsto hlim_u (Eventually.of_forall hfin_union)) hZ_real.le).trans
        (by linarith))
  exact measure_mono_null (fun ω (hlim : Tendsto (fun n ↦ X n ω) atTop (𝓝 0)) ↦ by
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hη_pos))
    exact Set.mem_iUnion.mpr ⟨K, fun n hn ↦ hK n (by omega), hlim⟩)
    (measure_iUnion_null fun k ↦ hEN_null (N₀ + k) (Nat.le_add_right _ _))

/-- **Dichotomy Upgrade under Quadratic Excitation and Linear Conditional Variance**: combining
`ProbabilityTheory.trap_escape_of_quadratic_excitation_and_linear_variance` with an almost-sure
dichotomy toward `0` or `[xStar, ∞)` yields `μ {ω | Tendsto (fun n ↦ X n ω) atTop (𝓝 0)} = 0`
and `∀ᵐ ω ∂μ, ∀ y < xStar, ∀ᶠ n in atTop, y ≤ X n ω`. -/
theorem ae_trap_escape_of_quadratic_excitation_and_linear_variance
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {X γ : ℕ → Ω → ℝ} {c_l c_u c_1 c_0 C_1 C_2 η xStar : ℝ}
    (hX_adp : StronglyAdapted ℱ X)
    (hX_nn : ∀ n ω, 0 ≤ X n ω) (hX_L2 : ∀ n, MemLp (X n) 2 μ)
    (hcl_pos : 0 < c_l) (hcu_pos : 0 < c_u) (hc1_nn : 0 ≤ c_1) (hc0_pos : 0 < c_0)
    (hC1_nn : 0 ≤ C_1) (hC2_nn : 0 ≤ C_2) (hη_pos : 0 < η)
    (hγ_bounds : ∀ n : ℕ, ∀ ω, c_l / ((n : ℝ) + 1) ≤ γ n ω ∧ γ n ω ≤ c_u / ((n : ℝ) + 1))
    (hdrift : ∃ N_0 : ℕ, ∀ n ≥ N_0, ∀ᵐ ω ∂μ, X n ω < η →
      c_1 * γ n ω * X n ω + c_0 * (γ n ω) ^ 2 ≤ μ[fun ω' ↦ X (n + 1) ω' - X n ω' | ℱ n] ω)
    (hvar : ∃ N_0 : ℕ, ∀ n ≥ N_0, ∀ᵐ ω ∂μ, X n ω < η →
      μ[fun ω' ↦ (X (n + 1) ω' - X n ω') ^ 2 | ℱ n] ω ≤
        (γ n ω) ^ 2 * (C_1 * X n ω + C_2 * (γ n ω) ^ 2))
    (hdich : ∀ᵐ ω ∂μ,
      Tendsto (fun n ↦ X n ω) atTop (𝓝 0) ∨ ∀ y < xStar, ∀ᶠ n in atTop, y ≤ X n ω) :
    μ {ω | Tendsto (fun n ↦ X n ω) atTop (𝓝 0)} = 0 ∧
      ∀ᵐ ω ∂μ, ∀ y < xStar, ∀ᶠ n in atTop, y ≤ X n ω := by
  have h0 := trap_escape_of_quadratic_excitation_and_linear_variance hX_adp hX_nn hX_L2
    hcl_pos hcu_pos hc1_nn hc0_pos hC1_nn hC2_nn hη_pos hγ_bounds hdrift hvar
  exact ⟨h0, hdich.mp ((ae_iff.mpr (by simpa only [not_not] using h0)).mono
    fun ω h1 hd ↦ hd.resolve_left h1)⟩

end DoublingEscapeStep

/-! ### Non-vacuity and sharpness witnesses on `Bool` -/

section Witnesses

private lemma condExp_cantelli_bot (f : Bool → ℝ) :
    cantelliFairCoinMeasure[f | cantelliFairCoinFiltration 0] =
      fun _ ↦ (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  let : IsProbabilityMeasure cantelliFairCoinMeasure :=
    isProbabilityMeasure_cantelliFairCoinMeasure
  rw [cantelliFairCoinFiltration_apply_zero, condExp_bot]; ext
  rw [cantelliFairCoinMeasure_def, integral_add_measure
    (Integrable.smul_measure Integrable.of_finite (by simp))
    (Integrable.smul_measure Integrable.of_finite (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_inv, smul_eq_mul]

private lemma condExp_cantelli_succ (f : Bool → ℝ) (k : ℕ) :
    cantelliFairCoinMeasure[f | cantelliFairCoinFiltration (k + 1)] = f := by
  let : IsProbabilityMeasure cantelliFairCoinMeasure :=
    isProbabilityMeasure_cantelliFairCoinMeasure
  exact condExp_of_stronglyMeasurable (cantelliFairCoinFiltration.le (k + 1))
    (by rw [cantelliFairCoinFiltration_apply_succ]
        exact (@Measurable.of_discrete Bool ℝ ⊤ _ _ f).stronglyMeasurable) Integrable.of_finite

private lemma adapted_cantelli_of_zero_const {f : ℕ → Bool → ℝ} {c : ℝ}
    (h0 : ∀ ω, f 0 ω = c) : StronglyAdapted cantelliFairCoinFiltration f := fun n ↦ by
  cases n with
  | zero =>
    rw [cantelliFairCoinFiltration_apply_zero, show f 0 = fun _ ↦ c from funext h0]
    exact stronglyMeasurable_const
  | succ k =>
    rw [cantelliFairCoinFiltration_apply_succ]
    exact (@Measurable.of_discrete Bool ℝ ⊤ _ _ (f (k + 1))).stronglyMeasurable

/-- Joint non-vacuity witness on `cantelliFairCoinMeasure` over `Bool` for
`trap_escape_of_quadratic_excitation_and_linear_variance` and
`ae_trap_escape_of_quadratic_excitation_and_linear_variance`. -/
theorem exists_trap_escape_linear_variance_bool :
    ∃ (X γ : ℕ → Bool → ℝ),
      StronglyAdapted cantelliFairCoinFiltration X ∧
      StronglyAdapted cantelliFairCoinFiltration γ ∧
      (∀ n ω, 0 ≤ X n ω) ∧ (∀ n, MemLp (X n) 2 cantelliFairCoinMeasure) ∧
      (∀ n : ℕ, ∀ ω, (1 : ℝ) / ((n : ℝ) + 1) ≤ γ n ω ∧ γ n ω ≤ (1 : ℝ) / ((n : ℝ) + 1)) ∧
      (∀ n : ℕ, ∀ᵐ ω ∂cantelliFairCoinMeasure, X n ω < (2 : ℝ) →
        (0 : ℝ) * γ n ω * X n ω + (1 / 6 : ℝ) * (γ n ω) ^ 2 ≤
          cantelliFairCoinMeasure[fun ω' ↦ X (n + 1) ω' - X n ω' |
            cantelliFairCoinFiltration n] ω) ∧
      (∀ n : ℕ, ∀ᵐ ω ∂cantelliFairCoinMeasure, X n ω < (2 : ℝ) →
        cantelliFairCoinMeasure[fun ω' ↦ (X (n + 1) ω' - X n ω') ^ 2 |
          cantelliFairCoinFiltration n] ω ≤
            (γ n ω) ^ 2 * ((0 : ℝ) * X n ω + (1 : ℝ) * (γ n ω) ^ 2)) ∧
      cantelliFairCoinMeasure {ω | Tendsto (fun n ↦ X n ω) atTop (𝓝 0)} = 0 ∧
      ∀ᵐ ω ∂cantelliFairCoinMeasure, ∀ y < (1 : ℝ), ∀ᶠ n in atTop, y ≤ X n ω := by
  let : IsProbabilityMeasure cantelliFairCoinMeasure :=
    isProbabilityMeasure_cantelliFairCoinMeasure
  let X : ℕ → Bool → ℝ
    | 0, _ => 1 / 2
    | n + 1, ω => (if ω then (5 / 4 : ℝ) else 1) - (1 / 2 : ℝ) * ((n : ℝ) + 2)⁻¹
  let γ : ℕ → Bool → ℝ := fun n _ ↦ ((n : ℝ) + 1)⁻¹
  have hX_adp := adapted_cantelli_of_zero_const (f := X) (c := 1 / 2) fun _ ↦ rfl
  have hX_bd : ∀ n ω, 0 ≤ X n ω ∧ X n ω ≤ 5 / 4 := fun n ω ↦ by
    cases n with
    | zero => norm_num [X]
    | succ k =>
      have hk1 : (0 : ℝ) < ((k : ℝ) + 2)⁻¹ := by positivity
      have hk2 : ((k : ℝ) + 2)⁻¹ ≤ 1 / 2 := by
        rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      cases ω <;> dsimp only [X] <;> constructor <;> norm_num <;> linarith
  have hX_nn : ∀ n ω, 0 ≤ X n ω := fun n ω ↦ (hX_bd n ω).1
  have hX_L2 : ∀ n, MemLp (X n) 2 cantelliFairCoinMeasure := fun n ↦
    MemLp.of_bound ((hX_adp n).mono (cantelliFairCoinFiltration.le n)).aestronglyMeasurable
      (5 / 4) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hX_nn n ω)]; exact (hX_bd n ω).2)
  have hγ_b : ∀ n : ℕ, ∀ ω, (1 : ℝ) / ((n : ℝ) + 1) ≤ γ n ω ∧ γ n ω ≤ (1 : ℝ) / ((n : ℝ) + 1) :=
    fun n _ ↦ ⟨(one_div _).le, (one_div _).ge⟩
  have hdiff : ∀ k ω, X (k + 2) ω - X (k + 1) ω = 1 / (2 * ((k : ℝ) + 2) * ((k : ℝ) + 3)) :=
    fun k ω ↦ by dsimp only [X]; push_cast; field_simp; ring
  have hdrift : ∀ n : ℕ, ∀ᵐ ω ∂cantelliFairCoinMeasure, X n ω < (2 : ℝ) →
      (0 : ℝ) * γ n ω * X n ω + (1 / 6 : ℝ) * (γ n ω) ^ 2 ≤
        cantelliFairCoinMeasure[fun ω' ↦ X (n + 1) ω' - X n ω' |
          cantelliFairCoinFiltration n] ω := fun n ↦ by
    cases n with
    | zero => rw [condExp_cantelli_bot]; exact ae_of_all _ fun _ _ ↦ by simp [X, γ]; norm_num
    | succ k =>
      rw [condExp_cantelli_succ]; refine ae_of_all _ fun ω _ ↦ ?_
      have h1 : (1 / 6 : ℝ) * (γ (k + 1) ω) ^ 2 ≤ 1 / (2 * ((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
        dsimp only [γ]; push_cast; rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring,
          inv_pow, one_div, one_div, ← mul_inv_rev, mul_comm _ 6]
        exact inv_anti₀ (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
      simpa only [zero_mul, zero_add] using h1.trans_eq (hdiff k ω).symm
  have hvar : ∀ n : ℕ, ∀ᵐ ω ∂cantelliFairCoinMeasure, X n ω < (2 : ℝ) →
      cantelliFairCoinMeasure[fun ω' ↦ (X (n + 1) ω' - X n ω') ^ 2 |
        cantelliFairCoinFiltration n] ω ≤
          (γ n ω) ^ 2 * ((0 : ℝ) * X n ω + (1 : ℝ) * (γ n ω) ^ 2) := fun n ↦ by
    cases n with
    | zero => rw [condExp_cantelli_bot]; exact ae_of_all _ fun _ _ ↦ by simp [X, γ]; norm_num
    | succ k =>
      rw [condExp_cantelli_succ]; refine ae_of_all _ fun ω _ ↦ ?_
      rw [hdiff k ω]; dsimp only [γ]; push_cast; simp only [zero_mul, zero_add, one_mul]
      rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring, one_div, ← mul_pow, ← sq]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      rw [inv_pow]; exact inv_anti₀ (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
  have hdich : ∀ᵐ ω ∂cantelliFairCoinMeasure,
      Tendsto (fun n ↦ X n ω) atTop (𝓝 0) ∨ ∀ y < (1 : ℝ), ∀ᶠ n in atTop, y ≤ X n ω := by
    refine ae_of_all _ fun ω ↦ Or.inr fun y hy ↦ ?_
    obtain ⟨K, hK⟩ := eventually_atTop.mp ((tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).eventually
        (Iio_mem_nhds (by linarith : 0 < 2 * (1 - y))))
    refine eventually_atTop.mpr ⟨K + 1, fun n hn ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; rw [show K + 1 + k = (K + k) + 1 by omega]
    have h1 : (1 : ℝ) ≤ if ω then (5 / 4 : ℝ) else 1 := by cases ω <;> norm_num
    have hinv_le := hK (K + k + 1) (by omega)
    dsimp only [Function.comp_apply] at hinv_le
    rw [show (((K + k + 1 : ℕ) : ℝ) + 1) = (((K + k : ℕ) : ℝ) + 2) by push_cast; ring] at hinv_le
    dsimp only [X]; linarith
  have hres := ae_trap_escape_of_quadratic_excitation_and_linear_variance hX_adp
    hX_nn hX_L2 zero_lt_one zero_lt_one le_rfl (by norm_num)
    le_rfl zero_le_one (by norm_num) hγ_b ⟨0, fun n _ ↦ hdrift n⟩ ⟨0, fun n _ ↦ hvar n⟩ hdich
  exact ⟨X, γ, hX_adp, fun _ ↦ stronglyMeasurable_const, hX_nn, hX_L2, hγ_b, hdrift, hvar,
    hres.1, hres.2⟩

/-- Sharpness counterexample on `cantelliFairCoinMeasure` over `Bool` when quadratic excitation
fails (`c_0 = 0`): `X 0 _ = 1 / 2`, `X (n + 1) true = 1`, `X (n + 1) false = 0` satisfies every
hypothesis except `c_0 > 0`, yet converges to `0` with probability `1 / 2`. -/
theorem exists_linear_variance_tendsto_zero_without_excitation_bool :
    ∃ (X γ : ℕ → Bool → ℝ),
      StronglyAdapted cantelliFairCoinFiltration X ∧
      StronglyAdapted cantelliFairCoinFiltration γ ∧
      (∀ n ω, 0 ≤ X n ω) ∧ (∀ n, MemLp (X n) 2 cantelliFairCoinMeasure) ∧
      (∀ n : ℕ, ∀ ω, (1 : ℝ) / ((n : ℝ) + 1) ≤ γ n ω ∧ γ n ω ≤ (1 : ℝ) / ((n : ℝ) + 1)) ∧
      (∀ n : ℕ, ∀ᵐ ω ∂cantelliFairCoinMeasure, X n ω < (1 : ℝ) →
        (0 : ℝ) * γ n ω * X n ω + (0 : ℝ) * (γ n ω) ^ 2 ≤
          cantelliFairCoinMeasure[fun ω' ↦ X (n + 1) ω' - X n ω' |
            cantelliFairCoinFiltration n] ω) ∧
      (∀ n : ℕ, ∀ᵐ ω ∂cantelliFairCoinMeasure, X n ω < (1 : ℝ) →
        cantelliFairCoinMeasure[fun ω' ↦ (X (n + 1) ω' - X n ω') ^ 2 |
          cantelliFairCoinFiltration n] ω ≤
            (γ n ω) ^ 2 * ((1 : ℝ) * X n ω + (1 : ℝ) * (γ n ω) ^ 2)) ∧
      cantelliFairCoinMeasure {ω | Tendsto (fun n ↦ X n ω) atTop (𝓝 0)} = (1 / 2 : ℝ≥0∞) := by
  let : IsProbabilityMeasure cantelliFairCoinMeasure :=
    isProbabilityMeasure_cantelliFairCoinMeasure
  let X : ℕ → Bool → ℝ | 0, _ => 1 / 2 | _ + 1, true => 1 | _ + 1, false => 0
  let γ : ℕ → Bool → ℝ := fun n _ ↦ ((n : ℝ) + 1)⁻¹
  have hX_adp := adapted_cantelli_of_zero_const (f := X) (c := 1 / 2) fun _ ↦ rfl
  have hX_nn : ∀ n ω, 0 ≤ X n ω := fun n ω ↦ by
    cases n with | zero => norm_num [X] | succ => cases ω <;> norm_num [X]
  have hX_L2 : ∀ n, MemLp (X n) 2 cantelliFairCoinMeasure := fun n ↦
    MemLp.of_bound ((hX_adp n).mono (cantelliFairCoinFiltration.le n)).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        cases n with | zero => norm_num [X] | succ => cases ω <;> norm_num [X])
  refine ⟨X, γ, hX_adp, fun _ ↦ stronglyMeasurable_const, hX_nn, hX_L2,
    fun n _ ↦ ⟨(one_div _).le, (one_div _).ge⟩, fun n ↦ ?_, fun n ↦ ?_, ?_⟩
  · cases n with
    | zero => rw [condExp_cantelli_bot]; exact ae_of_all _ fun _ _ ↦ by norm_num [X]
    | succ => rw [condExp_cantelli_succ]; exact ae_of_all _ fun ω _ ↦ by cases ω <;> norm_num [X]
  · cases n with
    | zero => rw [condExp_cantelli_bot]; exact ae_of_all _ fun _ _ ↦ by norm_num [X, γ]
    | succ k =>
      rw [condExp_cantelli_succ]; refine ae_of_all _ fun ω _ ↦ ?_
      rw [show X (k + 2) ω - X (k + 1) ω = 0 by cases ω <;> simp [X], zero_pow two_ne_zero]
      have := hX_nn (k + 1) ω; positivity
  · have hset : {ω : Bool | Tendsto (fun n ↦ X n ω) atTop (𝓝 0)} = {false} := by
      ext ω; cases ω
      · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, iff_true]
        exact tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; simp [Nat.add_comm 1 k, X]
      · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Bool.true_eq_false, iff_false]
        exact fun hlim ↦ by
          have h1 : (1 : ℝ) = 0 :=
            tendsto_nhds_unique (by simp [X]) ((tendsto_add_atTop_iff_nat 1).mpr hlim)
          norm_num at h1
    rw [hset, cantelliFairCoinMeasure_apply]; simp [Set.indicator]

end Witnesses

end ProbabilityTheory
