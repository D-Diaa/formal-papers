module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.BharaliPuiseux
public import PaperLib.Analysis.SeveralComplexVariablesDbar.BharaliDegree

import PaperLib.Analysis.SeveralComplexVariablesDbar.NoellAlgebra
import TauCeti.Analysis.Polynomial.Puiseux.Monic
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Non-existence of Analytic Harmonic Curves Off the Harmonic Lines

Proves `no_harmonic_curve_off_lines` for a pluriharmonic-free homogeneous `2k`-degree PSH
polynomial `P = hermitianPart Q` on `ℂ²` rotated so that `u (![1, 0]) > 0` (Bharali–Stensønes
2009, Proposition 3.2): any holomorphic disc `f : ball 0 r → ℂ²` along which `P ∘ f = Re ∘ h`
starting at a point `f 0 ≠ 0` NOT lying on a harmonic complex line of `P` must be constant.

The proof uses `BharaliPuiseux` for discrete root-of-unity averages and the homogenized family
`homogFamilyInf`, `TauCeti.Polynomial.exists_analyticOnNhd_prod_X_sub_C_powerSubstitution_ball`
for Puiseux splitting, and `BharaliDegree.exists_harmonic_slopes_sum_lt_k` for the strict total
order bound `∑ j, p j < k`.
-/

@[expose] public section

open Filter Metric Set
open scoped BigOperators ComplexConjugate ContDiff Polynomial Topology

namespace Complex

section BranchBound

/-- Scaling a harmonic complex line by a nonzero scalar preserves harmonicity for
pluriharmonic-free homogeneous `hermitianPart Q`. -/
private lemma isHarmonicOnComplexLine_smul {k : ℕ} (hk : 1 ≤ k) {Q : BivarMixedPoly}
    (hQ_pf : IsPluriharmonicFreeBivarPoly Q)
    (hQ_deg : ∀ a ∈ Q.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = 2 * k)
    {v : EuclideanSpace ℂ (Fin 2)} {c : ℂ} (hc : c ≠ 0)
    (hv_harm : IsHarmonicOnComplexLine 2 (hermitianPart Q) v) :
    IsHarmonicOnComplexLine 2 (hermitianPart Q) (c • v) := by
  have hcv_ne : c • v ≠ 0 := smul_ne_zero hc hv_harm.1
  have hzero := hermitianPart_smul_eq_zero_of_isHarmonic hk hQ_pf hQ_deg hv_harm
  refine isHarmonicOnComplexLine_of_eq_re_pow_bharali (k := k) hcv_ne 0 fun ζ ↦ ?_
  rw [smul_smul, hzero (ζ * c), mul_zero, Complex.zero_re]

/-- Real arithmetic contradiction from discrete-average lower and upper bounds. -/
private lemma avg_growth_contradiction {A₀ C_tot C_up ρ : ℝ} {D : ℕ}
    (hA₀ : 0 < A₀) (hC_tot : 0 ≤ C_tot) (hC_up : 0 ≤ C_up)
    (hρ_pos : 0 < ρ) (hρ_le_1 : ρ ≤ 1) (hD : 1 ≤ D)
    (hρ_err : ρ ≤ A₀ / (2 * (C_tot + 1)))
    (hρ_up : ρ ≤ A₀ / (4 * (C_up + 1)))
    (havg : A₀ * (ρ⁻¹) ^ D - C_tot * ρ * (ρ⁻¹) ^ D ≤ C_up) : False := by
  have h1 : C_tot * ρ ≤ A₀ / 2 := by
    have h := (le_div_iff₀ (by linarith : 0 < 2 * (C_tot + 1))).mp hρ_err
    linarith
  have hinv_ge : ρ⁻¹ ≤ (ρ⁻¹) ^ D := by
    have h := pow_le_pow_right₀ ((one_le_inv₀ hρ_pos).mpr hρ_le_1) hD
    rwa [pow_one] at h
  have hlow : (A₀ / 2) * ρ⁻¹ ≤ C_up := by
    calc (A₀ / 2) * ρ⁻¹ ≤ (A₀ / 2) * (ρ⁻¹) ^ D := by gcongr
      _ ≤ (A₀ - C_tot * ρ) * (ρ⁻¹) ^ D := by gcongr; linarith
      _ = A₀ * (ρ⁻¹) ^ D - C_tot * ρ * (ρ⁻¹) ^ D := by ring
      _ ≤ C_up := havg
  have hmul := mul_le_mul_of_nonneg_right hlow hρ_pos.le
  rw [mul_assoc, inv_mul_cancel₀ hρ_pos.ne', mul_one] at hmul
  have h2 : C_up * ρ ≤ A₀ / 4 := by
    have h := (le_div_iff₀ (by linarith : 0 < 4 * (C_up + 1))).mp hρ_up
    linarith
  linarith

/-- Sharp Puiseux branch order bound `q * k ≤ n * p` derived by comparing the discrete
root-of-unity averages of `Re (w₀ (γ t))` and the local leading term `h_lead (ξ t)`. -/
private lemma branch_order_ge_qk {k q n p l a b : ℕ} (_hk : 1 ≤ k) (_hq : 1 ≤ q) (hn : 1 ≤ n)
    (hl : 1 ≤ l) (_ha : 1 ≤ a) (hb : 1 ≤ b)
    (hp_eq : 2 * p = 2 * l * a) (hkp_eq : 2 * k - 2 * p = 2 * l * b)
    {Q : BivarMixedPoly} {w₀ : MvPolynomial (Fin 2) ℂ} (hw₀_deg : w₀.totalDegree ≤ 2 * k)
    {α_j : ℂ} {c : ℕ → ℂ} {C_rem : ℝ} (hc_pos : 0 < (c l).re) (hC_nn : 0 ≤ C_rem)
    (hrem_bd : ∀ z : EuclideanSpace ℂ (Fin 2), ‖z.ofLp 0 - α_j * z.ofLp 1‖ ≤ ‖z.ofLp 1‖ →
      |hermitianPart Q z -
          univarMixedEval (2 * l) c ((z.ofLp 0 - α_j * z.ofLp 1) ^ a * z.ofLp 1 ^ b)| ≤
        C_rem * ‖z.ofLp 0 - α_j * z.ofLp 1‖ ^ (2 * p + 1) *
          ‖z.ofLp 1‖ ^ (2 * k - 2 * p - 1))
    {r_p : ℝ} (hr_p : 0 < r_p) {ζ φ : ℂ → ℂ}
    (hζ_an : AnalyticAt ℂ ζ 0) (hζ_0 : ζ 0 = α_j)
    (hφ_an : AnalyticAt ℂ φ 0) (hφ_0 : φ 0 ≠ 0)
    (hfac : ∀ᶠ t in 𝓝 (0 : ℂ), ζ t - α_j = t ^ n * φ t)
    (hPw₀ : ∀ t ∈ ball (0 : ℂ) r_p, t ≠ 0 →
      hermitianPart Q (WithLp.toLp 2 ![ζ t * (t ^ q)⁻¹, (t ^ q)⁻¹]) =
        (MvPolynomial.eval ![ζ t * (t ^ q)⁻¹, (t ^ q)⁻¹] w₀).re) :
    q * k ≤ n * p := by
  by_contra hlt
  push Not at hlt
  have h2lb_pos : 0 < 2 * l * b := by positivity
  have h2p_lt : 2 * p < 2 * k := by omega
  have h2k_eq : 2 * k = 2 * l * (a + b) := by
    have hsum : 2 * p + (2 * k - 2 * p) = 2 * k := Nat.add_sub_of_le h2p_lt.le
    rw [hkp_eq, hp_eq] at hsum
    linarith [mul_add (2 * l) a b]
  have hk_eq : k = l * (a + b) := by nlinarith
  have hpl : p = l * a := by nlinarith
  have hE_lt : n * a < q * (a + b) := by
    have hmul : l * (n * a) < l * (q * (a + b)) := by
      have : n * (l * a) < q * (l * (a + b)) := by rw [← hpl, ← hk_eq]; exact hlt
      linarith
    exact Nat.lt_of_mul_lt_mul_left hmul
  let E : ℕ := q * (a + b) - n * a
  have hE_pos : 1 ≤ E := by omega
  have h2p_nq : n * (2 * p) ≤ 2 * k * q := by nlinarith
  have h2lE : 2 * l * E = 2 * k * q - n * (2 * p) := by
    dsimp only [E]
    zify [hE_lt.le, h2p_nq]
    have hkp : (2 * k : ℤ) = 2 * l * (a + b) := by exact_mod_cast h2k_eq
    have hpp : (2 * p : ℤ) = 2 * l * a := by exact_mod_cast hp_eq
    nlinarith
  let M : ℕ := 2 * k * q
  let N : ℕ := max (M + 1) (2 * l * E + 1)
  have hMN : M < N := lt_of_lt_of_le (Nat.lt_succ_self M) (le_max_left _ _)
  have hEN : 2 * l * E < N := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let F_w0 : ℂ → ℂ := fun t ↦
    ∑ m ∈ Finset.range (2 * k + 1),
      (t ^ q) ^ (2 * k - m) *
        MvPolynomial.eval ![ζ t, 1] (MvPolynomial.homogeneousComponent m w₀)
  have hF_an : AnalyticAt ℂ F_w0 0 := by
    refine Finset.analyticAt_fun_sum _ fun m _ ↦ ?_
    refine ((analyticAt_id.pow q).pow (2 * k - m)).fun_mul ?_
    have heq : (fun t : ℂ ↦ MvPolynomial.eval ![ζ t, 1]
          (MvPolynomial.homogeneousComponent m w₀)) =
        fun t ↦ ∑ j ∈ Finset.range (m + 1),
          (((mvPolyFin2Equiv w₀).coeff j).coeff (m - j)) * (ζ t) ^ j :=
      funext fun t ↦ eval_homogeneousComponent_z_one w₀ m (ζ t)
    rw [heq]
    exact Finset.analyticAt_fun_sum _ fun j _ ↦ analyticAt_const.fun_mul (hζ_an.pow j)
  obtain ⟨δ_w, hδ_w, C_up, hCup_nn, hup⟩ := discrete_avg_w0_bound hF_an M N hMN
  obtain ⟨δ_fac, hδ_fac, hfac_ball⟩ := Metric.eventually_nhds_iff.mp hfac
  obtain ⟨δ_ζ, hδ_ζ, hζ_ball⟩ := Metric.continuousAt_iff.mp hζ_an.continuousAt 1 zero_lt_one
  obtain ⟨δ_φ, hδ_φ, hφ_ball⟩ := Metric.continuousAt_iff.mp hφ_an.continuousAt 1 zero_lt_one
  let g_φ : ℂ → ℂ := fun t ↦ (φ t) ^ a
  have hg_an : AnalyticAt ℂ g_φ 0 := hφ_an.pow a
  have hds_an : AnalyticAt ℂ (dslope g_φ 0) 0 := hg_an.dslope 0
  obtain ⟨δ_ds, hδ_ds, hds_ball⟩ := Metric.continuousAt_iff.mp hds_an.continuousAt 1 zero_lt_one
  let δ : ℝ := min (min (min r_p 1) (min δ_w δ_fac)) (min (min δ_ζ δ_φ) δ_ds)
  have hδ_pos : 0 < δ := by positivity
  let M_1 : ℝ := ‖φ 0‖ + 1
  have hM1_nn : 0 ≤ M_1 := by positivity
  let L_φ : ℝ := ‖dslope g_φ 0 0‖ + 1
  have hLφ_nn : 0 ≤ L_φ := by positivity
  let c₀ : ℂ := φ 0
  let w : ℂ := c₀ ^ a
  have hw_ne : w ≠ 0 := pow_ne_zero a hφ_0
  let M_φ : ℝ := ‖w‖ + L_φ + 1
  have hMφ_pos : 0 < M_φ := by positivity
  let S_c : ℝ := ∑ m ∈ Finset.Ico 1 (2 * l), ‖c m‖
  have hSc_nn : 0 ≤ S_c := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let C_lip : ℝ := S_c * ((2 * l : ℕ) : ℝ) * M_φ ^ (2 * l - 1) * L_φ
  let C_err : ℝ := C_rem * M_1 ^ (2 * p + 1)
  have hClip_nn : 0 ≤ C_lip := by positivity
  have hCerr_nn : 0 ≤ C_err := by positivity
  let A₀ : ℝ := (c l).re * ‖w‖ ^ (2 * l)
  have hA₀_pos : 0 < A₀ := mul_pos hc_pos (pow_pos (norm_pos_iff.mpr hw_ne) _)
  suffices hρ_abs : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ρ < r_p → ρ < δ_w → ρ < δ_fac →
      ρ < δ_ζ → ρ < δ_φ → ρ < δ_ds →
      ρ ≤ A₀ / (2 * (C_lip + C_err + 1)) → ρ ≤ A₀ / (4 * (C_up + 1)) → False by
    let ρ₀ : ℝ := min (δ / 2)
      (min (A₀ / (2 * (C_lip + C_err + 1))) (A₀ / (4 * (C_up + 1))))
    have hρ₀_lt_δ : ρ₀ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    exact hρ_abs ρ₀ (by positivity)
      (by
        have : δ ≤ 1 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
        linarith)
      (hρ₀_lt_δ.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)))
      (hρ₀_lt_δ.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)))
      (hρ₀_lt_δ.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)))
      (hρ₀_lt_δ.trans_le (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)))
      (hρ₀_lt_δ.trans_le (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)))
      (hρ₀_lt_δ.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_right _ _))
  intro ρ hρ_pos hρ_le_1 hρ_lt_rp hρ_lt_dw hρ_lt_dfac hρ_lt_dζ hρ_lt_dφ hρ_lt_dds
    hρ_err hρ_up
  have hpt : ∀ s ∈ Finset.range N,
      univarMixedEval (2 * l) c ((rootPt N ρ s ^ E)⁻¹ * w) -
          (C_lip + C_err) * ρ * (ρ⁻¹) ^ (2 * l * E) ≤
        ((rootPt N ρ s ^ M)⁻¹ * F_w0 (rootPt N ρ s)).re := by
    intro s _
    set t := rootPt N ρ s
    have ht_norm : ‖t‖ = ρ := norm_rootPt N hρ_pos.le s
    have ht_ne : t ≠ 0 := rootPt_ne_zero N hρ_pos s
    have htq_ne : t ^ q ≠ 0 := pow_ne_zero q ht_ne
    have ht_rp : t ∈ ball (0 : ℂ) r_p := by rw [mem_ball_zero_iff, ht_norm]; exact hρ_lt_rp
    have ht_fac : ζ t - α_j = t ^ n * φ t := hfac_ball (by
      rw [dist_zero_right, ht_norm]; exact hρ_lt_dfac)
    have hζ_le1 : ‖ζ t - α_j‖ ≤ 1 := by
      have h1 := hζ_ball (by rw [dist_zero_right, ht_norm]; exact hρ_lt_dζ)
      rw [dist_eq_norm, hζ_0] at h1
      exact h1.le
    have hφ_le : ‖φ t‖ ≤ M_1 := by
      have h1 := hφ_ball (by rw [dist_zero_right, ht_norm]; exact hρ_lt_dφ)
      rw [dist_eq_norm] at h1
      have h2 := norm_sub_norm_le (φ t) (φ 0)
      linarith
    have hds_le : ‖dslope g_φ 0 t‖ ≤ L_φ := by
      have h1 := hds_ball (by rw [dist_zero_right, ht_norm]; exact hρ_lt_dds)
      rw [dist_eq_norm] at h1
      have h2 := norm_sub_norm_le (dslope g_φ 0 t) (dslope g_φ 0 0)
      linarith
    have hg_diff : ‖(φ t) ^ a - w‖ ≤ L_φ * ρ := by
      have hd_eq : (φ t) ^ a - w = t * dslope g_φ 0 t := by
        have h := sub_smul_dslope g_φ 0 t
        simpa [g_φ, w, c₀, sub_zero, smul_eq_mul] using h.symm
      rw [hd_eq, norm_mul, ht_norm]
      exact (mul_le_mul_of_nonneg_left hds_le hρ_pos.le).trans (by linarith)
    have hg_le : ‖(φ t) ^ a‖ ≤ M_φ := by
      have h2 := norm_sub_norm_le ((φ t) ^ a) w
      have h3 : L_φ * ρ ≤ L_φ := mul_le_of_le_one_right hLφ_nn hρ_le_1
      linarith
    have hw_le : ‖w‖ ≤ M_φ := by linarith
    let γ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![ζ t * (t ^ q)⁻¹, (t ^ q)⁻¹]
    have hFw0_eq : (t ^ M)⁻¹ * F_w0 t = MvPolynomial.eval ![ζ t * (t ^ q)⁻¹, (t ^ q)⁻¹] w₀ := by
      have hsc := pow_mul_eval_scale_eq_sum_homogeneousComponent (g := w₀) hw₀_deg htq_ne ![ζ t, 1]
      have hvec : (fun i : Fin 2 ↦ (![ζ t, 1] : Fin 2 → ℂ) i * (t ^ q)⁻¹) =
          ![ζ t * (t ^ q)⁻¹, (t ^ q)⁻¹] := by
        ext i; fin_cases i <;> simp
      rw [hvec] at hsc
      have hM_eq : (t ^ q) ^ (2 * k) = t ^ M := by
        rw [← pow_mul, show q * (2 * k) = M by dsimp only [M]; ring]
      have hF_is : F_w0 t = (t ^ q) ^ (2 * k) *
          MvPolynomial.eval ![ζ t * (t ^ q)⁻¹, (t ^ q)⁻¹] w₀ := by
        simpa [F_w0] using hsc.symm
      rw [hF_is, hM_eq, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero M ht_ne), one_mul]
    have hP_eq : hermitianPart Q γ = ((t ^ M)⁻¹ * F_w0 t).re := by
      rw [hFw0_eq]; exact hPw₀ t ht_rp ht_ne
    have hγ0 : γ.ofLp 0 - α_j * γ.ofLp 1 = (ζ t - α_j) * (t ^ q)⁻¹ := by
      simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have hγ1 : γ.ofLp 1 = (t ^ q)⁻¹ := rfl
    have hcone : ‖γ.ofLp 0 - α_j * γ.ofLp 1‖ ≤ ‖γ.ofLp 1‖ := by
      rw [hγ0, hγ1, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hζ_le1
    have hξ_eq : (γ.ofLp 0 - α_j * γ.ofLp 1) ^ a * (γ.ofLp 1) ^ b =
        (t ^ E)⁻¹ * (φ t) ^ a := by
      rw [hγ0, hγ1, ht_fac]
      have hsp : t ^ (q * (a + b)) = t ^ (n * a) * t ^ E := by
        rw [← pow_add, show n * a + E = q * (a + b) by omega]
      have hqab : ((t ^ q)⁻¹) ^ a * ((t ^ q)⁻¹) ^ b = (t ^ (q * (a + b)))⁻¹ := by
        rw [← pow_add, inv_pow, ← pow_mul]
      calc (t ^ n * φ t * (t ^ q)⁻¹) ^ a * ((t ^ q)⁻¹) ^ b
          = t ^ (n * a) * (φ t) ^ a * (((t ^ q)⁻¹) ^ a * ((t ^ q)⁻¹) ^ b) := by
              rw [mul_pow, mul_pow, ← pow_mul]; ring
        _ = t ^ (n * a) * (t ^ (q * (a + b)))⁻¹ * (φ t) ^ a := by rw [hqab]; ring
        _ = (t ^ (n * a) * (t ^ (n * a))⁻¹) * (t ^ E)⁻¹ * (φ t) ^ a := by
              rw [hsp, mul_inv]; ring
        _ = (t ^ E)⁻¹ * (φ t) ^ a := by
              rw [mul_inv_cancel₀ (pow_ne_zero (n * a) ht_ne), one_mul]
    have herr1 : |hermitianPart Q γ - univarMixedEval (2 * l) c ((t ^ E)⁻¹ * (φ t) ^ a)| ≤
        C_err * ρ * (ρ⁻¹) ^ (2 * l * E) := by
      have hb1 := hrem_bd γ hcone
      rw [hξ_eq] at hb1
      refine hb1.trans ?_
      have hn0 : ‖γ.ofLp 0 - α_j * γ.ofLp 1‖ = ρ ^ n * ‖φ t‖ * (ρ⁻¹) ^ q := by
        rw [hγ0, ht_fac, norm_mul, norm_mul, norm_inv, norm_pow, norm_pow, ht_norm, inv_pow]
      have hn1 : ‖γ.ofLp 1‖ = (ρ⁻¹) ^ q := by
        rw [hγ1, norm_inv, norm_pow, ht_norm, inv_pow]
      rw [hn0, hn1]
      have hpow_le : (ρ ^ n * ‖φ t‖ * (ρ⁻¹) ^ q) ^ (2 * p + 1) ≤
          (ρ ^ n * M_1 * (ρ⁻¹) ^ q) ^ (2 * p + 1) :=
        pow_le_pow_left₀ (by positivity) (by gcongr) _
      have hrho_pow : (ρ ^ n * (ρ⁻¹) ^ q) ^ (2 * p + 1) * ((ρ⁻¹) ^ q) ^ (2 * k - 2 * p - 1) =
          ρ ^ n * (ρ⁻¹) ^ (2 * l * E) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add]
        have hq_exp : q * (2 * p + 1) + q * (2 * k - 2 * p - 1) = 2 * k * q := by
          have : 2 * p + 1 + (2 * k - 2 * p - 1) = 2 * k := by omega
          calc q * (2 * p + 1) + q * (2 * k - 2 * p - 1)
              = q * ((2 * p + 1) + (2 * k - 2 * p - 1)) := by ring
            _ = q * (2 * k) := by rw [this]
            _ = 2 * k * q := by ring
        rw [hq_exp, show n * (2 * p + 1) = n * (2 * p) + n by ring,
          show 2 * k * q = n * (2 * p) + 2 * l * E by omega, pow_add, pow_add]
        have hinv : ρ ^ (n * (2 * p)) * (ρ⁻¹) ^ (n * (2 * p)) = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hρ_pos.ne', one_pow]
        calc ρ ^ (n * (2 * p)) * ρ ^ n * ((ρ⁻¹) ^ (n * (2 * p)) * (ρ⁻¹) ^ (2 * l * E))
            = (ρ ^ (n * (2 * p)) * (ρ⁻¹) ^ (n * (2 * p))) *
                (ρ ^ n * (ρ⁻¹) ^ (2 * l * E)) := by ring
          _ = ρ ^ n * (ρ⁻¹) ^ (2 * l * E) := by rw [hinv, one_mul]
      have hpn_le : ρ ^ n ≤ ρ := pow_le_of_le_one hρ_pos.le hρ_le_1 (by omega)
      calc C_rem * (ρ ^ n * ‖φ t‖ * (ρ⁻¹) ^ q) ^ (2 * p + 1) *
              ((ρ⁻¹) ^ q) ^ (2 * k - 2 * p - 1)
          ≤ C_rem * (ρ ^ n * M_1 * (ρ⁻¹) ^ q) ^ (2 * p + 1) *
              ((ρ⁻¹) ^ q) ^ (2 * k - 2 * p - 1) := by gcongr
        _ = C_rem * M_1 ^ (2 * p + 1) *
              ((ρ ^ n * (ρ⁻¹) ^ q) ^ (2 * p + 1) * ((ρ⁻¹) ^ q) ^ (2 * k - 2 * p - 1)) := by
              rw [show ρ ^ n * M_1 * (ρ⁻¹) ^ q = M_1 * (ρ ^ n * (ρ⁻¹) ^ q) by ring, mul_pow]; ring
        _ = C_err * (ρ ^ n * (ρ⁻¹) ^ (2 * l * E)) := by rw [hrho_pow]
        _ ≤ C_err * (ρ * (ρ⁻¹) ^ (2 * l * E)) := by gcongr
        _ = C_err * ρ * (ρ⁻¹) ^ (2 * l * E) := by ring
    have herr2 : |univarMixedEval (2 * l) c ((t ^ E)⁻¹ * (φ t) ^ a) -
          univarMixedEval (2 * l) c ((t ^ E)⁻¹ * w)| ≤
        C_lip * ρ * (ρ⁻¹) ^ (2 * l * E) := by
      let B_r : ℝ := M_φ * (ρ⁻¹) ^ E
      have hBr_nn : 0 ≤ B_r := mul_nonneg hMφ_pos.le (pow_nonneg (inv_nonneg.mpr hρ_pos.le) _)
      have htE_norm : ‖(t ^ E)⁻¹‖ = (ρ⁻¹) ^ E := by
        rw [norm_inv, norm_pow, ht_norm, inv_pow]
      have hz1 : ‖(t ^ E)⁻¹ * (φ t) ^ a‖ ≤ B_r := by
        rw [norm_mul, htE_norm, mul_comm]
        exact mul_le_mul_of_nonneg_right hg_le (pow_nonneg (inv_nonneg.mpr hρ_pos.le) _)
      have hz2 : ‖(t ^ E)⁻¹ * w‖ ≤ B_r := by
        rw [norm_mul, htE_norm, mul_comm]
        exact mul_le_mul_of_nonneg_right hw_le (pow_nonneg (inv_nonneg.mpr hρ_pos.le) _)
      have hsub := abs_univarMixedEval_sub_le (d := 2 * l) (by omega) c hBr_nn hz1 hz2
      refine hsub.trans ?_
      have hdiff : ‖(t ^ E)⁻¹ * (φ t) ^ a - (t ^ E)⁻¹ * w‖ ≤ (ρ⁻¹) ^ E * (L_φ * ρ) := by
        rw [← mul_sub, norm_mul, htE_norm]
        exact mul_le_mul_of_nonneg_left hg_diff (pow_nonneg (inv_nonneg.mpr hρ_pos.le) _)
      calc S_c * ((2 * l : ℕ) : ℝ) * B_r ^ (2 * l - 1) *
              ‖(t ^ E)⁻¹ * (φ t) ^ a - (t ^ E)⁻¹ * w‖
          ≤ S_c * ((2 * l : ℕ) : ℝ) * B_r ^ (2 * l - 1) * ((ρ⁻¹) ^ E * (L_φ * ρ)) := by gcongr
        _ = S_c * ((2 * l : ℕ) : ℝ) * M_φ ^ (2 * l - 1) * L_φ * ρ *
              (((ρ⁻¹) ^ E) ^ (2 * l - 1) * (ρ⁻¹) ^ E) := by
              simp only [B_r, mul_pow]; ring
        _ = C_lip * ρ * (ρ⁻¹) ^ (2 * l * E) := by
              have hexp : ((ρ⁻¹) ^ E) ^ (2 * l - 1) * (ρ⁻¹) ^ E = (ρ⁻¹) ^ (2 * l * E) := by
                rw [← pow_succ, show 2 * l - 1 + 1 = 2 * l by omega, ← pow_mul, mul_comm E]
              rw [hexp]
    rw [← hP_eq]
    have h1 := (abs_le.mp herr1).1
    have h2 := (abs_le.mp herr2).1
    linarith only [h1, h2]
  have havg_lo : A₀ * (ρ⁻¹) ^ (2 * l * E) - (C_lip + C_err) * ρ * (ρ⁻¹) ^ (2 * l * E) ≤
      (N : ℝ)⁻¹ * ∑ s ∈ Finset.range N,
        ((rootPt N ρ s ^ M)⁻¹ * F_w0 (rootPt N ρ s)).re := by
    have hdiv : (N : ℝ)⁻¹ * ∑ s ∈ Finset.range N,
          (univarMixedEval (2 * l) c ((rootPt N ρ s ^ E)⁻¹ * w) -
            (C_lip + C_err) * ρ * (ρ⁻¹) ^ (2 * l * E)) ≤
        (N : ℝ)⁻¹ * ∑ s ∈ Finset.range N,
          ((rootPt N ρ s ^ M)⁻¹ * F_w0 (rootPt N ρ s)).re :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (inv_nonneg.mpr hN_pos.le)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_sub, ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul,
      discrete_avg_univarMixedEval_exact hl hE_pos hEN c w ρ] at hdiv
    exact hdiv
  have havg_hi : (N : ℝ)⁻¹ * ∑ s ∈ Finset.range N,
      ((rootPt N ρ s ^ M)⁻¹ * F_w0 (rootPt N ρ s)).re ≤ C_up :=
    (le_abs_self _).trans (hup ρ hρ_pos hρ_lt_dw)
  exact avg_growth_contradiction hA₀_pos (add_nonneg hClip_nn hCerr_nn) hCup_nn hρ_pos hρ_le_1
    (by nlinarith : 1 ≤ 2 * l * E)
    hρ_err hρ_up (havg_lo.trans havg_hi)

/-- Vanishing order count along a single slope `α_j`: if `P_j ≠ 0` evaluates `g'` along
`![α_j * w, w]` and the branches `ζ i` factor `homogFamilyInf g' d (t ^ q)` with
`ζ i t - α_j = t ^ n_of i * φ_of i t` for `j_of i = j`, then `∑_{j_of i = j} n_of i ≤ q * d`. -/
private lemma fiber_order_sum_le {d q r_h : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q)
    {g' : MvPolynomial (Fin 2) ℂ} (hg'_deg : g'.totalDegree ≤ d)
    (htop : ((mvPolyFin2Equiv g').coeff d).coeff 0 = 1)
    {r_p : ℝ} (hr_p : 0 < r_p) {ζ : Fin d → ℂ → ℂ}
    (hζ_an : ∀ i, AnalyticOnNhd ℂ (ζ i) (ball 0 r_p))
    (hfac_t : ∀ t ∈ ball (0 : ℂ) r_p,
      homogFamilyInf g' d (t ^ q) = ∏ i : Fin d, (Polynomial.X - Polynomial.C (ζ i t)))
    {α : Fin r_h → ℂ} {j_of : Fin d → Fin r_h}
    {n_of : Fin d → ℕ} {φ_of : Fin d → ℂ → ℂ}
    (hφ_an : ∀ i, AnalyticAt ℂ (φ_of i) 0)
    (hfac_of : ∀ i, ∀ᶠ t in 𝓝 (0 : ℂ), ζ i t - α (j_of i) = t ^ n_of i * φ_of i t)
    {j : Fin r_h} {P_j : Polynomial ℂ} (hPj_ne : P_j ≠ 0)
    (hPj_eval : ∀ w : ℂ, P_j.eval w = MvPolynomial.eval ![α j * w, w] g') :
    ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ j_of i = j), n_of i ≤ q * d := by
  classical
  let S_j : Finset (Fin d) := Finset.univ.filter (fun i ↦ j_of i = j)
  let N_j : ℕ := ∑ i ∈ S_j, n_of i
  by_contra hgt
  push Not at hgt
  obtain ⟨R_big, _hRbig_1, hRbig⟩ := poly_eval_norm_ge_half_leadingCoeff hPj_ne
  have hL_pos : 0 < ‖P_j.leadingCoeff‖ :=
    norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hPj_ne)
  have hball_i : ∀ i : Fin d, ∃ δ_i > 0, ∃ M_i : ℝ, 1 ≤ M_i ∧
      ∀ t ∈ ball (0 : ℂ) δ_i,
        ‖α j - ζ i t‖ ≤ M_i ∧
        (j_of i = j → ζ i t - α j = t ^ n_of i * φ_of i t ∧ ‖φ_of i t‖ ≤ M_i) := by
    intro i
    obtain ⟨δ1, hδ1, hfac1⟩ := Metric.eventually_nhds_iff.mp (hfac_of i)
    obtain ⟨δ2, hδ2, hζ2⟩ := Metric.continuousAt_iff.mp
      ((hζ_an i 0 (mem_ball_self hr_p)).continuousAt) 1 zero_lt_one
    obtain ⟨δ3, hδ3, hφ3⟩ := Metric.continuousAt_iff.mp (hφ_an i).continuousAt 1 zero_lt_one
    refine ⟨min (min δ1 δ2) δ3, by positivity,
      max 1 (max (‖α j - ζ i 0‖ + 1) (‖φ_of i 0‖ + 1)), le_max_left _ _, fun t ht ↦ ?_⟩
    rw [mem_ball_zero_iff] at ht
    have ht1 : dist t 0 < δ1 := by
      rw [dist_zero_right]; exact ht.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have ht2 : dist t 0 < δ2 := by
      rw [dist_zero_right]; exact ht.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have ht3 : dist t 0 < δ3 := by
      rw [dist_zero_right]; exact ht.trans_le (min_le_right _ _)
    refine ⟨?_, fun hj_eq ↦ ⟨?_, ?_⟩⟩
    · have h1 := hζ2 ht2
      rw [dist_eq_norm] at h1
      have h2 : α j - ζ i t = (α j - ζ i 0) - (ζ i t - ζ i 0) := by ring
      rw [h2]
      exact ((norm_sub_le _ _).trans (by linarith)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · simpa [hj_eq] using hfac1 ht1
    · have h1 := hφ3 ht3
      rw [dist_eq_norm] at h1
      have h2 := norm_sub_norm_le (φ_of i t) (φ_of i 0)
      exact (by linarith : ‖φ_of i t‖ ≤ ‖φ_of i 0‖ + 1).trans
        ((le_max_right _ _).trans (le_max_right _ _))
  choose δ_i hδi_pos M_i hMi_1 hMi_spec using hball_i
  have hfin_d : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let δ_min : ℝ := min (min r_p 1) ((Finset.univ : Finset (Fin d)).inf' hfin_d δ_i)
  have hδ_min_pos : 0 < δ_min := by
    refine lt_min (lt_min hr_p zero_lt_one) ?_
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hfin_d δ_i
    rw [hi₀]; exact hδi_pos i₀
  let M_tot : ℝ := (Finset.univ : Finset (Fin d)).sup' hfin_d M_i
  have hMtot_1 : 1 ≤ M_tot := by
    obtain ⟨i₀, _⟩ := hfin_d
    exact (hMi_1 i₀).trans (Finset.le_sup' M_i (Finset.mem_univ i₀))
  let ρ : ℝ := min (δ_min / 2)
    (min (R_big⁻¹) (‖P_j.leadingCoeff‖ / (4 * (M_tot ^ d + 1))))
  have hρ_pos : 0 < ρ := by positivity
  have hρ_lt_δ : ρ < δ_min := (min_le_left _ _).trans_lt (half_lt_self hδ_min_pos)
  have hρ_le_1 : ρ ≤ 1 := hρ_lt_δ.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρ_lt_rp : ρ < r_p := hρ_lt_δ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hρ_ball : (ρ : ℂ) ∈ ball (0 : ℂ) r_p := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]; exact hρ_lt_rp
  have hρq_ne : (ρ : ℂ) ^ q ≠ 0 := pow_ne_zero q (Complex.ofReal_ne_zero.mpr hρ_pos.ne')
  have hW_ge : R_big ≤ ‖((ρ : ℂ) ^ q)⁻¹‖ := by
    rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
    have hRbig_pos : 0 < R_big := by linarith
    have hρ_le_inv : ρ ≤ R_big⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
    have hρq_le : ρ ^ q ≤ R_big⁻¹ :=
      (pow_le_of_le_one hρ_pos.le hρ_le_1 (by omega : q ≠ 0)).trans hρ_le_inv
    rw [inv_eq_one_div, le_div_iff₀ (pow_pos hρ_pos q)]
    have hmul := mul_le_mul_of_nonneg_left hρq_le hRbig_pos.le
    rwa [mul_inv_cancel₀ hRbig_pos.ne'] at hmul
  have hlo : (‖P_j.leadingCoeff‖ / 2) * ρ ^ (q * d) ≤
      ‖(homogFamilyInf g' d ((ρ : ℂ) ^ q)).eval (α j)‖ := by
    rw [eval_homogFamilyInf_ne_zero hg'_deg htop hρq_ne, ← hPj_eval, norm_mul, norm_pow,
      norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le, ← pow_mul]
    have h1 := hRbig _ hW_ge
    calc (‖P_j.leadingCoeff‖ / 2) * ρ ^ (q * d)
        = ρ ^ (q * d) * (‖P_j.leadingCoeff‖ / 2) := by ring
      _ ≤ ρ ^ (q * d) * ‖P_j.eval ((ρ : ℂ) ^ q)⁻¹‖ := by gcongr
  have hhi : ‖(homogFamilyInf g' d ((ρ : ℂ) ^ q)).eval (α j)‖ ≤ M_tot ^ d * ρ ^ N_j := by
    rw [hfac_t (ρ : ℂ) hρ_ball, Polynomial.eval_prod, norm_prod]
    have hterm_le : ∀ i : Fin d,
        ‖(Polynomial.X - Polynomial.C (ζ i (ρ : ℂ))).eval (α j)‖ ≤
          M_tot * (if j_of i = j then ρ ^ n_of i else 1) := by
      intro i
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      have hmem_i : (ρ : ℂ) ∈ ball (0 : ℂ) (δ_i i) := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
        exact hρ_lt_δ.trans_le ((min_le_right _ _).trans
          (Finset.inf'_le δ_i (Finset.mem_univ i)))
      have hMi_le : M_i i ≤ M_tot := Finset.le_sup' M_i (Finset.mem_univ i)
      by_cases hij : j_of i = j
      · rw [ite_eq_left hij]
        obtain ⟨hfac_eq, hφ_bd⟩ := (hMi_spec i (ρ : ℂ) hmem_i).2 hij
        have hns : ‖α j - ζ i (ρ : ℂ)‖ = ‖ζ i (ρ : ℂ) - α j‖ := norm_sub_rev _ _
        rw [hns, hfac_eq, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hρ_pos.le, mul_comm]
        exact mul_le_mul_of_nonneg_right (hφ_bd.trans hMi_le) (pow_nonneg hρ_pos.le _)
      · rw [ite_eq_right hij, mul_one]
        exact (hMi_spec i (ρ : ℂ) hmem_i).1.trans hMi_le
    calc ∏ i : Fin d, ‖(Polynomial.X - Polynomial.C (ζ i (ρ : ℂ))).eval (α j)‖
        ≤ ∏ i : Fin d, (M_tot * (if j_of i = j then ρ ^ n_of i else 1)) := by
            gcongr with i _; exact hterm_le i
      _ = (∏ _i : Fin d, M_tot) *
            (∏ i : Fin d, if j_of i = j then ρ ^ n_of i else 1) := Finset.prod_mul_distrib
      _ = M_tot ^ d * ρ ^ N_j := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Finset.prod_filter,
              Finset.prod_pow_eq_pow_sum]
  have hNj_gt : q * d < N_j := hgt
  have hcomb : (‖P_j.leadingCoeff‖ / 2) * ρ ^ (q * d) ≤ M_tot ^ d * ρ ^ N_j := hlo.trans hhi
  have hsplit : ρ ^ N_j = ρ ^ (q * d) * ρ ^ (N_j - q * d) := by
    rw [← pow_add, Nat.add_sub_of_le hNj_gt.le]
  rw [hsplit] at hcomb
  have hcancel : ‖P_j.leadingCoeff‖ / 2 ≤ M_tot ^ d * ρ ^ (N_j - q * d) := by
    have hpos_qd : 0 < ρ ^ (q * d) := pow_pos hρ_pos _
    nlinarith
  have hpow_le : ρ ^ (N_j - q * d) ≤ ρ :=
    pow_le_of_le_one hρ_pos.le hρ_le_1 (by omega : N_j - q * d ≠ 0)
  have hMρ : M_tot ^ d * ρ ≤ ‖P_j.leadingCoeff‖ / 4 := by
    have h1 : ρ ≤ ‖P_j.leadingCoeff‖ / (4 * (M_tot ^ d + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hp : 0 < 4 * (M_tot ^ d + 1) := by positivity
    have h2 := (le_div_iff₀ hp).mp h1
    have hMtot_nn : 0 ≤ M_tot ^ d := by positivity
    nlinarith
  have hle2 : M_tot ^ d * ρ ^ (N_j - q * d) ≤ M_tot ^ d * ρ := by gcongr
  linarith

/-- **Bharali–Stensønes non-existence of analytic harmonic curves off the harmonic lines.**
If `P = hermitianPart Q` is homogeneous of degree `2k`, pluriharmonic-free, PSH, with no
homogeneous holomorphic harmonic curve and `u (![1, 0]) > 0`, then any holomorphic disc
`f : ball 0 r → ℂ²` along which `P ∘ f = Re ∘ h` starting at `f 0 ≠ 0` off all harmonic complex
lines of `P` is constant on `ball 0 r`. -/
theorem no_harmonic_curve_off_lines {k : ℕ} (hk : 1 ≤ k) {Q : BivarMixedPoly}
    (hQ_pf : IsPluriharmonicFreeBivarPoly Q)
    (hQ_deg : ∀ a ∈ Q.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = 2 * k)
    (hQ_psh : IsPlurisubharmonicOn (fun z ↦ (hermitianPart Q z : EReal)) univ)
    (hQ_nc : ¬ HasHomogeneousHolomorphicHarmonicCurve (hermitianPart Q))
    (hu_pos : 0 < hermitianPart (circAvgPoly k Q) (WithLp.toLp 2 ![1, 0]))
    {r : ℝ} (hr : 0 < r) {f : ℂ → EuclideanSpace ℂ (Fin 2)} {h : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball 0 r)) (hh : AnalyticOnNhd ℂ h (ball 0 r))
    (hPf : ∀ ζ ∈ ball 0 r, hermitianPart Q (f ζ) = (h ζ).re)
    (hf0_ne : f 0 ≠ 0)
    (hf0_nh : ¬ IsHarmonicOnComplexLine 2 (hermitianPart Q) (f 0)) :
    ∀ ζ ∈ ball 0 r, f ζ = f 0 := by
  classical
  by_contra hnc_all
  push Not at hnc_all
  obtain ⟨ζ_far, hζ_far, hne_far⟩ := hnc_all
  have hP_sm : ContDiff ℝ ∞ (hermitianPart Q) := contDiff_hermitianPart Q
  have hP_cont : Continuous (hermitianPart Q) := hP_sm.continuous
  have hP_hom : IsRealHomogeneous 2 (2 * k : ℝ) (hermitianPart Q) :=
    isRealHomogeneous_hermitianPart_even hQ_deg
  have hP_hom_nat : IsRealHomogeneous 2 ((2 * k : ℕ) : ℝ) (hermitianPart Q) := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hP_hom
  obtain ⟨Q_real, hQr_hom, hPQ⟩ :=
    exists_mvPoly_of_contDiff_isRealHomogeneous hP_sm hP_hom_nat
  let r' : ℝ := r / 4
  have hr' : 0 < r' := by positivity
  have hsub : ball (0 : ℂ) r' ⊆ ball 0 r := ball_subset_ball (by dsimp only [r']; linarith)
  have hf' : AnalyticOnNhd ℂ f (ball 0 r') := hf.mono hsub
  have hf'_nc : ∃ ζ₀ ∈ ball (0 : ℂ) r', f ζ₀ ≠ f 0 := by
    by_contra hconst
    push Not at hconst
    have hdiff_an : AnalyticOnNhd ℂ (fun ζ ↦ f ζ - f 0) (ball 0 r) :=
      hf.sub analyticOnNhd_const
    have hev : ∀ᶠ ζ in 𝓝 (0 : ℂ), f ζ - f 0 = 0 :=
      Filter.eventually_of_mem (ball_mem_nhds 0 hr') fun ζ hζ ↦ sub_eq_zero.mpr (hconst ζ hζ)
    have hall := hdiff_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) r).isPreconnected (mem_ball_self hr) hev hζ_far
    exact hne_far (sub_eq_zero.mp hall)
  have h10_ne : (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℂ (Fin 2)) ≠ 0 := by
    intro h0; have := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x.ofLp 0) h0; simp at this
  have h10_nh : ¬ IsHarmonicOnComplexLine 2 (hermitianPart Q) (WithLp.toLp 2 ![1, 0]) := fun hh0 ↦
    hu_pos.ne' ((isHarmonicOnComplexLine_iff_circAvgPoly_eq_zero hk hQ_pf hQ_deg hQ_psh h10_ne).mp
      hh0)
  let I : Ideal (MvPolynomial (Fin 2) ℂ) :=
    MvPolynomial.vanishingIdeal ℂ ((fun ζ ↦ (f ζ).ofLp) '' ball (0 : ℂ) r')
  obtain ⟨w₀, hw₀_deg, hw₀_eq⟩ := segre_variety_harmonic_poly hQr_hom hPQ hr hf hh hPf
  by_cases hI_bot : I = ⊥
  · apply h10_nh
    refine isHarmonicOnComplexLine_one_zero_of_slice hk hP_cont hP_hom hw₀_deg 0 fun z ↦ ?_
    apply hw₀_eq
    intro p hp
    have hp0 : p = 0 := (Submodule.eq_bot_iff I).mp hI_bot p hp
    rw [hp0, map_zero]
  rcases exists_principal_gen_of_prime_mvPolyFin2 hr' hf' hf'_nc hI_bot with
      ⟨c₁, hI_slice⟩ | ⟨g, hg0, hgd_pos, hg_irr, hI_eq, _, u_sep, v_sep, s_sep, hs_ne, hbez⟩
  · apply h10_nh
    refine isHarmonicOnComplexLine_one_zero_of_slice hk hP_cont hP_hom hw₀_deg c₁ fun z ↦ ?_
    apply hw₀_eq
    intro p hp
    rw [hI_slice, Ideal.mem_span_singleton] at hp
    obtain ⟨q, rfl⟩ := hp
    rw [map_mul, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
    simp
  · let d : ℕ := g.totalDegree
    have hvan_g : ∀ z : Fin 2 → ℂ, MvPolynomial.eval z g = 0 →
        hermitianPart Q (WithLp.toLp 2 z) = (MvPolynomial.eval z w₀).re := by
      intro z hz
      apply hw₀_eq
      intro p hp
      rw [hI_eq, Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      rw [MvPolynomial.aeval_eq_eval, map_mul, hz, zero_mul]
    let c_top : ℂ := MvPolynomial.eval ![1, 0] (MvPolynomial.homogeneousComponent d g)
    by_cases hct : c_top = 0
    · exact h10_nh (isHarmonicOnComplexLine_one_zero_of_homogeneousComponent_zero hk hP_cont
        hP_hom hw₀_deg hg0 hvan_g hct)
    let g' : MvPolynomial (Fin 2) ℂ := MvPolynomial.C c_top⁻¹ * g
    have hg'_zero_iff : ∀ z : Fin 2 → ℂ, MvPolynomial.eval z g' = 0 ↔ MvPolynomial.eval z g = 0 :=
      fun z ↦ by
        simp only [g', map_mul, MvPolynomial.eval_C, mul_eq_zero, inv_eq_zero, hct, false_or]
    have hg'_deg : g'.totalDegree ≤ d := by
      have h1 : g'.totalDegree ≤ (MvPolynomial.C c_top⁻¹ : MvPolynomial (Fin 2) ℂ).totalDegree +
          g.totalDegree := MvPolynomial.totalDegree_mul _ _
      simpa [d] using h1
    have hG'_eq : mvPolyFin2Equiv g' =
        Polynomial.C (Polynomial.C c_top⁻¹) * mvPolyFin2Equiv g := by
      simp [g', map_mul, mvPolyFin2Equiv_C]
    have htop : ((mvPolyFin2Equiv g').coeff d).coeff 0 = 1 := by
      rw [hG'_eq, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
      have hc : ((mvPolyFin2Equiv g).coeff d).coeff 0 = c_top :=
        (eval_homogeneousComponent_one_zero g d).symm
      rw [hc, inv_mul_cancel₀ hct]
    have hg'_irr : Irreducible g' := by
      obtain ⟨u, hu⟩ : IsUnit (MvPolynomial.C c_top⁻¹ : MvPolynomial (Fin 2) ℂ) :=
        IsUnit.map MvPolynomial.C (isUnit_iff_ne_zero.mpr (inv_ne_zero hct))
      have hass : Associated g g' := ⟨u, by dsimp only [g']; rw [hu, mul_comm]⟩
      exact hass.irreducible_iff.mp hg_irr
    have hbez' : u_sep * mvPolyFin2Equiv g' + v_sep * (mvPolyFin2Equiv g').derivative =
        Polynomial.C (Polynomial.C c_top⁻¹ * s_sep) := by
      rw [hG'_eq, Polynomial.derivative_C_mul]
      have hmul := congrArg (fun p : (Polynomial ℂ)[X] ↦
          Polynomial.C (Polynomial.C c_top⁻¹) * p) hbez
      rw [mul_add, ← Polynomial.C_mul] at hmul
      linear_combination hmul
    let s'_sep : Polynomial ℂ := Polynomial.C c_top⁻¹ * s_sep
    have hs'_ne : s'_sep ≠ 0 := mul_ne_zero (by simp [hct]) hs_ne
    let M_root : ℝ := 1 + ∑ z ∈ s'_sep.roots.toFinset, ‖z‖
    have hMroot_pos : 0 < M_root := by
      have : 0 ≤ ∑ z ∈ s'_sep.roots.toFinset, ‖z‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith
    let R₀ : ℝ := M_root⁻¹
    have hR₀_pos : 0 < R₀ := inv_pos.mpr hMroot_pos
    have hsep_punc : ∀ s ∈ ball (0 : ℂ) R₀ \ {0}, (homogFamilyInf g' d s).Separable := by
      intro s hs
      have hs0 : s ≠ 0 := hs.2
      have hsn : ‖s‖ < R₀ := mem_ball_zero_iff.mp hs.1
      have hsn_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
      have hinv_gt : M_root < ‖s⁻¹‖ := by
        rw [norm_inv, inv_eq_one_div, lt_div_iff₀ hsn_pos]
        calc M_root * ‖s‖ < M_root * R₀ := mul_lt_mul_of_pos_left hsn hMroot_pos
          _ = 1 := mul_inv_cancel₀ hMroot_pos.ne'
      have hseval : s'_sep.eval s⁻¹ ≠ 0 := by
        intro h0
        have hmem : s⁻¹ ∈ s'_sep.roots.toFinset := by
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hs'_ne]; exact h0
        have hle : ‖s⁻¹‖ ≤ ∑ z ∈ s'_sep.roots.toFinset, ‖z‖ :=
          Finset.single_le_sum (f := fun z : ℂ ↦ ‖z‖) (fun _ _ ↦ norm_nonneg _) hmem
        linarith
      exact separable_homogFamilyInf_of_bezout hg'_deg htop hbez' hs0 hseval
    -- Puiseux splitting on `ball 0 r_p`.
    let q : ℕ := d.factorial
    have hq_pos : 1 ≤ q := Nat.factorial_pos d
    let r_p : ℝ := min R₀ 1 / 2
    have hr_p : 0 < r_p := by positivity
    have hr_p_le_R₀ : r_p ≤ R₀ := by dsimp only [r_p]; linarith [min_le_left R₀ 1]
    have hr_p_le_1 : r_p ≤ 1 := by dsimp only [r_p]; linarith [min_le_right R₀ 1]
    have hfit : r_p ^ q ≤ R₀ :=
      (pow_le_of_le_one hr_p.le hr_p_le_1 (Nat.factorial_ne_zero d)).trans hr_p_le_R₀
    let : ContractibleSpace (univ : Set (Fin 0 → ℂ)) :=
      convex_univ.contractibleSpace ⟨0, trivial⟩
    let : SimplyConnectedSpace (univ : Set (Fin 0 → ℂ)) :=
      SimplyConnectedSpace.ofContractible _
    let F_fam : (Fin 0 → ℂ) × ℂ → ℂ[X] := fun p ↦ homogFamilyInf g' d p.2
    have hF_an : ∀ i < d, AnalyticOnNhd ℂ (fun b ↦ (F_fam b).coeff i)
        ((univ : Set (Fin 0 → ℂ)) ×ˢ (ball 0 R₀ \ {0})) := fun i hi b _ ↦
      (analyticAt_coeff_homogFamilyInf g' d i hi b.2).comp analyticAt_snd
    have hF_cont : ∀ i < d, ContinuousOn (fun b ↦ (F_fam b).coeff i)
        ((univ : Set (Fin 0 → ℂ)) ×ˢ ball 0 R₀) := fun i hi b _ ↦
      ((analyticAt_coeff_homogFamilyInf g' d i hi b.2).continuousAt.comp
        continuous_snd.continuousAt).continuousWithinAt
    obtain ⟨roots_fam, hroots_an, hroots_fac, _⟩ :=
      TauCeti.Polynomial.exists_analyticOnNhd_prod_X_sub_C_powerSubstitution_ball (F := F_fam)
        isOpen_univ hF_an hF_cont (fun _ _ ↦ monic_homogFamilyInf g' d _)
        (fun _ _ ↦ natDegree_homogFamilyInf g' d _)
        (fun _ hb ↦ hsep_punc _ hb.2) (Nat.factorial_ne_zero d) hfit (dvd_refl _)
    let ζ : Fin d → ℂ → ℂ := fun i t ↦ roots_fam i (0, t)
    have hζ_an : ∀ i : Fin d, AnalyticOnNhd ℂ (ζ i) (ball 0 r_p) := fun i t ht ↦
      (hroots_an i (0, t) ⟨trivial, ht⟩).comp (analyticAt_const.prod analyticAt_id)
    have hfac_t : ∀ t ∈ ball (0 : ℂ) r_p,
        homogFamilyInf g' d (t ^ q) = ∏ i : Fin d, (Polynomial.X - Polynomial.C (ζ i t)) :=
      fun t ht ↦ hroots_fac (0, t) ⟨trivial, ht⟩
    obtain ⟨r_h, α, p, l, a, b, _h_lead, c, C_rem, _C_P, _hα_inj, hα_mem, hsum_lt, hspec⟩ :=
      exists_harmonic_slopes_sum_lt_k hk hQ_pf hQ_deg hQ_psh hQ_nc hu_pos
    have hhom_g' : MvPolynomial.homogeneousComponent d g' =
        MvPolynomial.C c_top⁻¹ * MvPolynomial.homogeneousComponent d g := by
      ext e
      dsimp only [g']
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_homogeneousComponent]
      split_ifs with he
      · rfl
      · simp
    have hroot_slope : ∀ i : Fin d, ∃ j : Fin r_h, ζ i 0 = α j := by
      intro i
      have hev0 : (homogFamilyInf g' d 0).eval (ζ i 0) = 0 := by
        have hf0 := hfac_t 0 (mem_ball_self hr_p)
        rw [zero_pow (by omega : q ≠ 0)] at hf0
        rw [hf0, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      rw [eval_homogFamilyInf_zero htop, hhom_g', map_mul, MvPolynomial.eval_C] at hev0
      have hroot_g : MvPolynomial.eval ![ζ i 0, 1] (MvPolynomial.homogeneousComponent d g) = 0 :=
        (mul_eq_zero.mp hev0).resolve_left (inv_ne_zero hct)
      have hharm := isHarmonicOnComplexLine_of_homogeneousComponent_root hk hP_cont hP_hom
        hw₀_deg hct hvan_g hroot_g
      have hv_ne : (WithLp.toLp 2 ![ζ i 0, 1] : EuclideanSpace ℂ (Fin 2)) ≠ 0 := by
        intro h0; have := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x.ofLp 1) h0; simp at this
      have hu0 := (isHarmonicOnComplexLine_iff_circAvgPoly_eq_zero hk hQ_pf hQ_deg hQ_psh
        hv_ne).mp hharm
      exact (hα_mem (ζ i 0)).mp hu0
    choose j_of hj_of using hroot_slope
    let P_j : Fin r_h → Polynomial ℂ := fun j ↦
      MvPolynomial.aeval ![Polynomial.C (α j) * Polynomial.X, Polynomial.X] g'
    have hPj_eval : ∀ (j : Fin r_h) (w : ℂ),
        (P_j j).eval w = MvPolynomial.eval ![α j * w, w] g' := by
      intro j w
      have hcomp : (Polynomial.evalRingHom w).comp
            (MvPolynomial.aeval ![Polynomial.C (α j) * Polynomial.X, Polynomial.X]).toRingHom =
          MvPolynomial.eval ![α j * w, w] := by
        apply MvPolynomial.ringHom_ext
        · intro c0; simp
        · intro idx; fin_cases idx <;> simp
      exact congrArg (fun φ ↦ φ g') hcomp
    have hPj_ne : ∀ j : Fin r_h, P_j j ≠ 0 := by
      intro j h0
      have hG'_root : (mvPolyFin2Equiv g').IsRoot (Polynomial.C (α j) * Polynomial.X) := by
        rw [Polynomial.IsRoot]
        have hcomp : (Polynomial.evalRingHom (Polynomial.C (α j) * Polynomial.X)).comp
              mvPolyFin2Equiv.toRingHom =
            (MvPolynomial.aeval ![Polynomial.C (α j) * Polynomial.X, Polynomial.X]).toRingHom := by
          apply MvPolynomial.ringHom_ext
          · intro c0; simp [mvPolyFin2Equiv_C]
          · intro idx; fin_cases idx <;> simp
        exact (congrArg (fun φ ↦ φ g') hcomp).trans h0
      have hdvd_G' : Polynomial.X - Polynomial.C (Polynomial.C (α j) * Polynomial.X) ∣
          mvPolyFin2Equiv g' := Polynomial.dvd_iff_isRoot.mpr hG'_root
      obtain ⟨Q_fac, hQ_fac⟩ := hdvd_G'
      let L_j : MvPolynomial (Fin 2) ℂ :=
        MvPolynomial.X 0 - MvPolynomial.C (α j) * MvPolynomial.X 1
      have hsym_L : mvPolyFin2Equiv.symm
          (Polynomial.X - Polynomial.C (Polynomial.C (α j) * Polynomial.X)) = L_j := by
        simp [L_j, mvPolyFin2Equiv_symm_C]
      have hmul_g' : g' = L_j * mvPolyFin2Equiv.symm Q_fac := by
        have := congrArg mvPolyFin2Equiv.symm hQ_fac
        simpa [hsym_L] using this
      have hLj_nu : ¬ IsUnit L_j := fun hu ↦ by
        have h1 := hu.map (MvPolynomial.eval (![0, 0] : Fin 2 → ℂ))
        have h0 : MvPolynomial.eval ![0, 0] L_j = 0 := by simp [L_j]
        rw [h0] at h1
        exact not_isUnit_zero h1
      have hQ_unit : IsUnit (mvPolyFin2Equiv.symm Q_fac) :=
        (hg'_irr.isUnit_or_isUnit hmul_g').resolve_left hLj_nu
      have hLj_mem : L_j ∈ I := by
        obtain ⟨u, hu⟩ := hQ_unit
        have hinv : L_j = g' * (↑u⁻¹ : MvPolynomial (Fin 2) ℂ) := by
          rw [hmul_g', ← hu, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
        rw [hinv]
        have hg'_mem : g' ∈ I := by
          dsimp only [I]
          rw [hI_eq, Ideal.mem_span_singleton]
          exact ⟨MvPolynomial.C c_top⁻¹, by dsimp only [g']; ring⟩
        exact I.mul_mem_right _ hg'_mem
      have h0_eq : (f 0).ofLp 0 = α j * (f 0).ofLp 1 := by
        have hv := hLj_mem (f 0).ofLp ⟨0, mem_ball_self hr', rfl⟩
        rw [MvPolynomial.aeval_eq_eval] at hv
        simpa [L_j, sub_eq_zero] using hv
      have hf0_1_ne : (f 0).ofLp 1 ≠ 0 := by
        intro h1
        apply hf0_ne
        ext idx; fin_cases idx
        · simpa [h1] using h0_eq
        · exact h1
      have hf0_smul : f 0 = (f 0).ofLp 1 • WithLp.toLp 2 ![α j, 1] := by
        ext idx; fin_cases idx
        · simp [h0_eq, mul_comm]
        · simp
      have hα_harm : IsHarmonicOnComplexLine 2 (hermitianPart Q) (WithLp.toLp 2 ![α j, 1]) := by
        have hv_ne : (WithLp.toLp 2 ![α j, 1] : EuclideanSpace ℂ (Fin 2)) ≠ 0 := by
          intro h0; have := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x.ofLp 1) h0; simp at this
        exact (isHarmonicOnComplexLine_iff_circAvgPoly_eq_zero hk hQ_pf hQ_deg hQ_psh hv_ne).mpr
          ((hα_mem (α j)).mpr ⟨j, rfl⟩)
      exact hf0_nh (hf0_smul ▸ isHarmonicOnComplexLine_smul hk hQ_pf hQ_deg hf0_1_ne hα_harm)
    have hbranch_fac : ∀ i : Fin d, ∃ (n_i : ℕ) (φ_i : ℂ → ℂ),
        1 ≤ n_i ∧ AnalyticAt ℂ φ_i 0 ∧ φ_i 0 ≠ 0 ∧
        ∀ᶠ t in 𝓝 (0 : ℂ), ζ i t - α (j_of i) = t ^ n_i * φ_i t := by
      intro i
      have hdiff_an : AnalyticOnNhd ℂ (fun t ↦ ζ i t - α (j_of i)) (ball 0 r_p) :=
        (hζ_an i).sub analyticOnNhd_const
      have hnot_ev : ¬ ∀ᶠ t in 𝓝 (0 : ℂ), ζ i t - α (j_of i) = 0 := by
        intro hev
        have hall : ∀ t ∈ ball (0 : ℂ) r_p, ζ i t = α (j_of i) := fun t ht ↦
          sub_eq_zero.mp (hdiff_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
            (convex_ball 0 r_p).isPreconnected (mem_ball_self hr_p) hev ht)
        have hinf : ∀ n : ℕ, (P_j (j_of i)).eval ((((r_p / 2) / ((n : ℝ) + 1) : ℝ) : ℂ) ^ q)⁻¹ =
            0 := by
          intro n
          let ρ_n : ℝ := (r_p / 2) / ((n : ℝ) + 1)
          have hρn_pos : 0 < ρ_n := by positivity
          have hρn_lt : ρ_n < r_p := by
            have h1 : ρ_n ≤ r_p / 2 := div_le_self (by positivity) (by linarith : (1 : ℝ) ≤ n + 1)
            linarith
          have hmem : (ρ_n : ℂ) ∈ ball (0 : ℂ) r_p := by
            rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hρn_pos.le]; exact hρn_lt
          have hne0 : (ρ_n : ℂ) ^ q ≠ 0 := pow_ne_zero q (Complex.ofReal_ne_zero.mpr hρn_pos.ne')
          have hev0 : (homogFamilyInf g' d ((ρ_n : ℂ) ^ q)).eval (α (j_of i)) = 0 := by
            rw [hfac_t (ρ_n : ℂ) hmem, Polynomial.eval_prod]
            refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
            simp [hall (ρ_n : ℂ) hmem]
          rw [eval_homogFamilyInf_ne_zero hg'_deg htop hne0] at hev0
          have hev1 : MvPolynomial.eval ![α (j_of i) * ((ρ_n : ℂ) ^ q)⁻¹, ((ρ_n : ℂ) ^ q)⁻¹] g' =
              0 := (mul_eq_zero.mp hev0).resolve_left (pow_ne_zero d hne0)
          rw [hPj_eval]
          exact hev1
        let seq : ℕ → ℂ := fun n ↦ ((((r_p / 2) / ((n : ℝ) + 1) : ℝ) : ℂ) ^ q)⁻¹
        have hseq_inj : Function.Injective seq := by
          intro m n hmn
          have h1 : (((r_p / 2) / ((m : ℝ) + 1)) ^ q)⁻¹ = (((r_p / 2) / ((n : ℝ) + 1)) ^ q)⁻¹ := by
            have hnorm := congrArg (fun z : ℂ ↦ ‖z‖) hmn
            dsimp only [seq] at hnorm
            rw [norm_inv, norm_inv, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hnorm
            exact hnorm
          have h2 : ((r_p / 2) / ((m : ℝ) + 1)) ^ q = ((r_p / 2) / ((n : ℝ) + 1)) ^ q :=
            inv_injective h1
          have h3 : (r_p / 2) / ((m : ℝ) + 1) = (r_p / 2) / ((n : ℝ) + 1) :=
            (pow_left_inj₀ (by positivity) (by positivity) (by omega : q ≠ 0)).mp h2
          rw [div_eq_mul_inv, div_eq_mul_inv] at h3
          have h4 : ((m : ℝ) + 1) = (n : ℝ) + 1 :=
            inv_injective (mul_left_cancel₀ (by positivity : r_p / 2 ≠ 0) h3)
          exact_mod_cast add_right_cancel h4
        have hfin : (Set.range seq).Finite := by
          refine Set.Finite.subset (P_j (j_of i)).roots.toFinset.finite_toSet ?_
          rintro _ ⟨n, rfl⟩
          rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (hPj_ne (j_of i))]
          exact hinf n
        exact Set.infinite_range_of_injective hseq_inj hfin
      obtain ⟨n_i, φ_i, hφ_an, hφ_ne, hfac_i⟩ :=
        ((hdiff_an 0 (mem_ball_self hr_p)).exists_eventuallyEq_pow_smul_ne_zero_iff).mpr hnot_ev
      have hfac_i' : ∀ᶠ t in 𝓝 (0 : ℂ), ζ i t - α (j_of i) = t ^ n_i * φ_i t := by
        filter_upwards [hfac_i] with t ht; simpa [sub_zero, smul_eq_mul] using ht
      have hn_pos : 1 ≤ n_i := by
        by_contra h0
        have hn0 : n_i = 0 := by omega
        have hat0 := hfac_i'.self_of_nhds
        simp only [hn0, pow_zero, one_mul, hj_of i, sub_self] at hat0
        exact hφ_ne hat0.symm
      exact ⟨n_i, φ_i, hn_pos, hφ_an, hφ_ne, hfac_i'⟩
    choose n_of φ_of hn_pos hφ_an hφ_ne hfac_of using hbranch_fac
    have hbranch_qk : ∀ i : Fin d, q * k ≤ n_of i * p (j_of i) := by
      intro i
      let j := j_of i
      obtain ⟨_hp1, _hp2, hl1, ha1, hb1, hpeq, hkpeq, _hcop, hcpos, hCnn, _hCP, hheq, _hcsym,
        _hsm, _hhom, _hpsh, hrem_bd, _, _⟩ := hspec j
      refine branch_order_ge_qk hk hq_pos (hn_pos i) hl1 ha1 hb1 hpeq hkpeq hw₀_deg hcpos hCnn
        (fun z hz ↦ by simpa [hheq] using hrem_bd z hz) hr_p
        (hζ_an i 0 (mem_ball_self hr_p)) (hj_of i) (hφ_an i) (hφ_ne i) (hfac_of i)
        fun t ht ht0 ↦ ?_
      have htq0 : t ^ q ≠ 0 := pow_ne_zero q ht0
      have hev0 : (homogFamilyInf g' d (t ^ q)).eval (ζ i t) = 0 := by
        rw [hfac_t t ht, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      rw [eval_homogFamilyInf_ne_zero hg'_deg htop htq0] at hev0
      have hg'0 : MvPolynomial.eval ![ζ i t * (t ^ q)⁻¹, (t ^ q)⁻¹] g' = 0 :=
        (mul_eq_zero.mp hev0).resolve_left (pow_ne_zero d htq0)
      exact hvan_g _ ((hg'_zero_iff _).mp hg'0)
    have hfiber_le : ∀ j : Fin r_h,
        ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ j_of i = j), n_of i ≤ q * d := fun j ↦
      fiber_order_sum_le hgd_pos hq_pos hg'_deg htop hr_p hζ_an hfac_t hφ_an hfac_of
        (hPj_ne j) (hPj_eval j)
    have hcard_le : ∀ j : Fin r_h,
        (Finset.univ.filter (fun i : Fin d ↦ j_of i = j)).card * k ≤ d * p j := by
      intro j
      let S_j := Finset.univ.filter (fun i : Fin d ↦ j_of i = j)
      have hsum_j : ∑ _i ∈ S_j, q * k ≤ ∑ i ∈ S_j, n_of i * p j := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hij : j_of i = j := (Finset.mem_filter.mp hi).2
        simpa [hij] using hbranch_qk i
      rw [Finset.sum_const, smul_eq_mul, ← Finset.sum_mul] at hsum_j
      have hstep : S_j.card * (q * k) ≤ (q * d) * p j :=
        hsum_j.trans (Nat.mul_le_mul_right (p j) (hfiber_le j))
      have hmul_q : q * (S_j.card * k) ≤ q * (d * p j) := by linarith
      exact Nat.le_of_mul_le_mul_left hmul_q (by omega : 0 < q)
    have hsum_all : (∑ j : Fin r_h,
          (Finset.univ.filter (fun i : Fin d ↦ j_of i = j)).card) * k ≤
        d * ∑ j : Fin r_h, p j := by
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ hcard_le j
    have hcard_eq : ∑ j : Fin r_h,
        (Finset.univ.filter (fun i : Fin d ↦ j_of i = j)).card = d := by
      have h1 := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (Fin d))) (t := (Finset.univ : Finset (Fin r_h)))
        (f := j_of) (fun _ _ ↦ Finset.mem_univ _)
      simpa [Finset.card_univ, Fintype.card_fin] using h1.symm
    rw [hcard_eq] at hsum_all
    have hk_le : k ≤ ∑ j : Fin r_h, p j :=
      Nat.le_of_mul_le_mul_left hsum_all (by omega : 0 < d)
    omega

end BranchBound

end Complex
