module

public import PaperLib.Analysis.Sobolev.SharpStability.WeightedCoercivity

import PaperLib.Analysis.Sobolev.WeightedHardy
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Talenti Weight Comparisons and Weighted Radial Hardy Inequalities

This module establishes pointwise algebraic comparisons for the Talenti radial weights
`|V'(r)|^{p-2}` and `V(y)^{p*-2}` as well as exterior and interior weighted radial Hardy
inequalities on `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`, `n + β - 2 > 0`). These estimates provide
the weighted cutoff control at infinity and near the origin needed for the subquadratic
`D^{1,p}_0(ℝⁿ)` linearized `p`-Laplace spectral gap and local Figalli–Zhang coercivity.

## Main declarations

* `TauCeti.exists_talenti_weight_bounds`:
  exterior (`1 ≤ r`) and interior (`0 < r ≤ 2`) two-sided power comparisons for
  `|talentiRadialDeriv n p r| ^ (p - 2)` and exterior upper bound for
  `talentiProfile p y ^ (sobolevConjugate n p - 2)`.
* `TauCeti.setLIntegral_compl_closedBall_rpow_sq_le`:
  exterior weighted radial Hardy inequality on `(closedBall 0 R)ᶜ` for `C¹` functions
  `u ∈ L^q(ℝⁿ)` (`0 < q`, `0 < n + β - 2`).
* `TauCeti.lintegral_rpow_sq_le_of_compactSupport`:
  global weighted radial Hardy inequality for compactly supported `C¹` functions
  (`0 < n + β - 2`).
-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Module Real Set
  TopologicalSpace Topology
open scoped ENNReal RealInnerProductSpace

namespace TauCeti

/-! ### 1. Talenti weight bounds and weighted radial Hardy inequalities -/

section RadialHardyWeights

/-- Exterior and interior algebraic comparisons for `|talentiRadialDeriv n p r| ^ (p - 2)` and
`talentiProfile p y ^ (sobolevConjugate n p - 2)`:
1. For `1 ≤ r`, `r ^ (-(n - 1)(p - 2)/(p - 1)) ≤ C₁ * |V'(r)| ^ (p - 2)` and
   `|V'(r)| ^ (p - 2) ≤ C₁ * r ^ (-(n - 1)(p - 2)/(p - 1))`.
2. For `0 < r ≤ 2`, `r ^ ((p - 2)/(p - 1)) ≤ C₁ * |V'(r)| ^ (p - 2)` and
   `|V'(r)| ^ (p - 2) ≤ C₁ * r ^ ((p - 2)/(p - 1))`.
3. For `1 ≤ ‖y‖`, `talentiProfile p y ^ (p* - 2) ≤ C₁ * ‖y‖ ^ (-(n - p)(p* - 2)/(p - 1))`. -/
theorem exists_talenti_weight_bounds {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    (hps2 : 2 < sobolevConjugate n p) :
    let β_ext := -((n : ℝ) - 1) * (p - 2) / (p - 1)
    let β_int := (p - 2) / (p - 1)
    ∃ C₁ > 0,
      (∀ r : ℝ, 1 ≤ r →
        r ^ β_ext ≤ C₁ * |talentiRadialDeriv n p r| ^ (p - 2) ∧
        |talentiRadialDeriv n p r| ^ (p - 2) ≤ C₁ * r ^ β_ext) ∧
      (∀ r : ℝ, 0 < r → r ≤ 2 →
        r ^ β_int ≤ C₁ * |talentiRadialDeriv n p r| ^ (p - 2) ∧
        |talentiRadialDeriv n p r| ^ (p - 2) ≤ C₁ * r ^ β_int) ∧
      (∀ y : EuclideanSpace ℝ (Fin n), 1 ≤ ‖y‖ →
        talentiProfile p y ^ (sobolevConjugate n p - 2) ≤
          C₁ * ‖y‖ ^ (-((n : ℝ) - p) * (sobolevConjugate n p - 2) / (p - 1))) := by
  intro β_ext β_int
  obtain ⟨hp0, hn0, hp1, hnp, hκ, hα⟩ :=
    show 0 < p ∧ (0 : ℝ) < n ∧ 0 < p - 1 ∧ 0 < (n : ℝ) - p ∧
        0 < talentiNormConst n p ∧ 0 < ((n : ℝ) - p) / (p - 1) from
      ⟨zero_lt_one.trans hp, (zero_lt_one.trans hp).trans hpn, sub_pos.mpr hp,
        sub_pos.mpr hpn, talentiNormConst_pos hp hpn,
        div_pos (sub_pos.mpr hpn) (sub_pos.mpr hp)⟩
  set A : ℝ := talentiNormConst n p * (((n : ℝ) - p) / (p - 1))
  have hA_pos : 0 < A := mul_pos hκ hα
  set p' : ℝ := p / (p - 1)
  have hp'_pos : 0 < p' := div_pos hp0 hp1
  set γ : ℝ := -(n : ℝ) / p * (p - 2)
  set K₁ : ℝ := max (2 ^ γ) (2 ^ (-γ))
  set K₂ : ℝ := (1 + (2 : ℝ) ^ p') ^ |γ|
  set K_A : ℝ := max (A ^ (p - 2)) (A ^ (-(p - 2)))
  set K_V : ℝ := talentiNormConst n p ^ (sobolevConjugate n p - 2)
  let C₁ : ℝ := K_A * K₁ + K_A * K₂ + K_V + 1
  have hC₁_pos : 0 < C₁ := by dsimp [C₁, K_A, K₁, K₂, K_V]; positivity
  have hV'_pow : ∀ {r : ℝ}, 0 < r →
      |talentiRadialDeriv n p r| ^ (p - 2) =
        A ^ (p - 2) * r ^ β_int * (1 + r ^ p') ^ γ := fun {r} hr ↦ by
    have h1r : 0 < 1 + r ^ p' := add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg hr.le _)
    rw [abs_talentiRadialDeriv_eq hp hpn hr.le,
      show talentiNormConst n p * (((n : ℝ) - p) / (p - 1)) = A from rfl,
      Real.mul_rpow (mul_nonneg hA_pos.le (Real.rpow_nonneg hr.le _)) (Real.rpow_nonneg h1r.le _),
      Real.mul_rpow hA_pos.le (Real.rpow_nonneg hr.le _),
      ← Real.rpow_mul hr.le, ← Real.rpow_mul h1r.le,
      show 1 / (p - 1) * (p - 2) = β_int by dsimp [β_int]; ring]
  refine ⟨C₁, hC₁_pos, fun r hr1 ↦ ?_, fun r hr0 hr2 ↦ ?_, fun y hy1 ↦ ?_⟩
  · have hr0 : 0 < r := zero_lt_one.trans_le hr1
    have hrp1 : 1 ≤ r ^ p' := Real.one_le_rpow hr1 hp'_pos.le
    have hrp0 : 0 < r ^ p' := zero_lt_one.trans_le hrp1
    set θ : ℝ := (1 + r ^ p') / r ^ p'
    have hθ_lo : 1 ≤ θ := (one_le_div hrp0).mpr (by linarith)
    have hθ_hi : θ ≤ 2 := (div_le_iff₀ hrp0).mpr (by linarith)
    have h1r_eq : 1 + r ^ p' = θ * r ^ p' := (div_mul_cancel₀ _ hrp0.ne').symm
    have hrew : |talentiRadialDeriv n p r| ^ (p - 2) = A ^ (p - 2) * θ ^ γ * r ^ β_ext := by
      rw [hV'_pow hr0, h1r_eq, Real.mul_rpow (zero_lt_one.trans_le hθ_lo).le hrp0.le,
        ← Real.rpow_mul hr0.le]
      have hexp : r ^ β_int * (θ ^ γ * r ^ (p' * γ)) = θ ^ γ * (r ^ β_int * r ^ (p' * γ)) := by ring
      have hsum : β_int + p' * γ = β_ext := by
        dsimp [β_int, p', γ, β_ext]; field_simp [hp0.ne', hp1.ne']; ring
      rw [mul_assoc (A ^ (p - 2)), hexp, ← Real.rpow_add hr0, hsum]; ring
    have hθ_pow_ub : θ ^ γ ≤ K₁ := by
      rcases le_total 0 γ with hγ | hγ
      · exact (Real.rpow_le_rpow (by linarith) hθ_hi hγ).trans (le_max_left _ _)
      · exact (Real.rpow_le_one_of_one_le_of_nonpos hθ_lo hγ).trans
          ((Real.one_le_rpow one_le_two (neg_nonneg.mpr hγ)).trans (le_max_right _ _))
    have hθ_pow_lb : θ ^ (-γ) ≤ K₁ := by
      rcases le_total 0 γ with hγ | hγ
      · exact (Real.rpow_le_one_of_one_le_of_nonpos hθ_lo (neg_nonpos.mpr hγ)).trans
          ((Real.one_le_rpow one_le_two hγ).trans (le_max_left _ _))
      · exact (Real.rpow_le_rpow (by linarith) hθ_hi (neg_nonneg.mpr hγ)).trans (le_max_right _ _)
    rw [hrew]
    constructor
    · have hinv : r ^ β_ext = A ^ (-(p - 2)) * θ ^ (-γ) * (A ^ (p - 2) * θ ^ γ * r ^ β_ext) := by
        have h1 : A ^ (-(p - 2)) * A ^ (p - 2) = 1 := by
          rw [← Real.rpow_add hA_pos, neg_add_cancel, Real.rpow_zero]
        have h2 : θ ^ (-γ) * θ ^ γ = 1 := by
          rw [← Real.rpow_add (zero_lt_one.trans_le hθ_lo), neg_add_cancel, Real.rpow_zero]
        calc r ^ β_ext = 1 * 1 * r ^ β_ext := by ring
          _ = (A ^ (-(p - 2)) * A ^ (p - 2)) * (θ ^ (-γ) * θ ^ γ) * r ^ β_ext := by rw [h1, h2]
          _ = A ^ (-(p - 2)) * θ ^ (-γ) * (A ^ (p - 2) * θ ^ γ * r ^ β_ext) := by ring
      rw [hinv]
      have hprod : A ^ (-(p - 2)) * θ ^ (-γ) ≤ C₁ := by
        calc A ^ (-(p - 2)) * θ ^ (-γ) ≤ K_A * K₁ :=
              mul_le_mul (le_max_right _ _) hθ_pow_lb (by positivity)
                (le_trans (by positivity) (le_max_left _ _))
          _ ≤ C₁ := by dsimp [C₁]; linarith [show 0 ≤ K_A * K₂ + K_V by positivity]
      calc A ^ (-(p - 2)) * θ ^ (-γ) * (A ^ (p - 2) * θ ^ γ * r ^ β_ext)
          ≤ C₁ * (A ^ (p - 2) * θ ^ γ * r ^ β_ext) :=
            mul_le_mul_of_nonneg_right hprod
              (mul_nonneg (mul_nonneg (Real.rpow_nonneg hA_pos.le (p - 2))
                (Real.rpow_nonneg (zero_lt_one.trans_le hθ_lo).le γ))
                (Real.rpow_nonneg hr0.le β_ext))
        _ = C₁ * (A ^ (p - 2) * θ ^ γ * r ^ β_ext) := rfl
        _ = C₁ * (A ^ (p - 2) * θ ^ γ * (A ^ (-(p - 2)) * θ ^ (-γ) *
              (A ^ (p - 2) * θ ^ γ * r ^ β_ext))) := by rw [← hinv]
    · have hprod : A ^ (p - 2) * θ ^ γ ≤ C₁ := by
        calc A ^ (p - 2) * θ ^ γ ≤ K_A * K₁ :=
              mul_le_mul (le_max_left _ _) hθ_pow_ub (by positivity)
                (le_trans (by positivity) (le_max_left _ _))
          _ ≤ C₁ := by dsimp [C₁]; linarith [show 0 ≤ K_A * K₂ + K_V by positivity]
      exact mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg hr0.le _)
  · have h1r_lo : 1 ≤ 1 + r ^ p' := le_add_of_nonneg_right (Real.rpow_nonneg hr0.le _)
    have h1r_hi : 1 + r ^ p' ≤ 1 + 2 ^ p' :=
      add_le_add le_rfl (Real.rpow_le_rpow hr0.le hr2 hp'_pos.le)
    have hpow_ub : ∀ s : ℝ, |s| = |γ| → (1 + r ^ p') ^ s ≤ K₂ := fun s hs ↦ by
      rcases le_total 0 s with hs0 | hs0
      · rw [abs_of_nonneg hs0] at hs
        dsimp [K₂]; rw [← hs]
        exact Real.rpow_le_rpow (zero_le_one.trans h1r_lo) h1r_hi hs0
      · exact (Real.rpow_le_one_of_one_le_of_nonpos h1r_lo hs0).trans
          (Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (abs_nonneg γ))
    rw [hV'_pow hr0]
    constructor
    · have hinv : r ^ β_int = A ^ (-(p - 2)) * (1 + r ^ p') ^ (-γ) *
          (A ^ (p - 2) * r ^ β_int * (1 + r ^ p') ^ γ) := by
        have h1 : A ^ (-(p - 2)) * A ^ (p - 2) = 1 := by
          rw [← Real.rpow_add hA_pos, neg_add_cancel, Real.rpow_zero]
        have h2 : (1 + r ^ p') ^ (-γ) * (1 + r ^ p') ^ γ = 1 := by
          rw [← Real.rpow_add (zero_lt_one.trans_le h1r_lo), neg_add_cancel, Real.rpow_zero]
        calc r ^ β_int = 1 * 1 * r ^ β_int := by ring
          _ = (A ^ (-(p - 2)) * A ^ (p - 2)) * ((1 + r ^ p') ^ (-γ) * (1 + r ^ p') ^ γ) *
                r ^ β_int := by rw [h1, h2]
          _ = A ^ (-(p - 2)) * (1 + r ^ p') ^ (-γ) *
                (A ^ (p - 2) * r ^ β_int * (1 + r ^ p') ^ γ) := by ring
      rw [hinv]
      have hprod : A ^ (-(p - 2)) * (1 + r ^ p') ^ (-γ) ≤ C₁ := by
        calc A ^ (-(p - 2)) * (1 + r ^ p') ^ (-γ) ≤ K_A * K₂ :=
              mul_le_mul (le_max_right _ _) (hpow_ub (-γ) (abs_neg γ)) (by positivity)
                (le_trans (by positivity) (le_max_left _ _))
          _ ≤ C₁ := by dsimp [C₁]; linarith [show 0 ≤ K_A * K₁ + K_V by positivity]
      calc A ^ (-(p - 2)) * (1 + r ^ p') ^ (-γ) * (A ^ (p - 2) * r ^ β_int * (1 + r ^ p') ^ γ)
          ≤ C₁ * (A ^ (p - 2) * r ^ β_int * (1 + r ^ p') ^ γ) :=
            mul_le_mul_of_nonneg_right hprod
              (mul_nonneg (mul_nonneg (Real.rpow_nonneg hA_pos.le (p - 2))
                (Real.rpow_nonneg hr0.le β_int))
                (Real.rpow_nonneg (zero_lt_one.trans_le h1r_lo).le γ))
        _ = C₁ * (A ^ (p - 2) * (A ^ (-(p - 2)) * (1 + r ^ p') ^ (-γ) *
              (A ^ (p - 2) * r ^ β_int * (1 + r ^ p') ^ γ)) * (1 + r ^ p') ^ γ) := by rw [← hinv]
    · rw [mul_right_comm]
      have hprod : A ^ (p - 2) * (1 + r ^ p') ^ γ ≤ C₁ := by
        calc A ^ (p - 2) * (1 + r ^ p') ^ γ ≤ K_A * K₂ :=
              mul_le_mul (le_max_left _ _) (hpow_ub γ rfl) (by positivity)
                (le_trans (by positivity) (le_max_left _ _))
          _ ≤ C₁ := by dsimp [C₁]; linarith [show 0 ≤ K_A * K₁ + K_V by positivity]
      exact mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg hr0.le _)
  · have hy0 : 0 < ‖y‖ := zero_lt_one.trans_le hy1
    have hps_sub : 0 < sobolevConjugate n p - 2 := sub_pos.mpr hps2
    have h1y : ‖y‖ ^ p' ≤ 1 + ‖y‖ ^ p' := le_add_of_nonneg_left zero_le_one
    have hraw : talentiRaw n p ‖y‖ ≤ ‖y‖ ^ (-((n : ℝ) - p) / (p - 1)) := by
      rw [talentiRaw_def]
      calc (1 + ‖y‖ ^ p') ^ (-((n : ℝ) - p) / p)
          ≤ (‖y‖ ^ p') ^ (-((n : ℝ) - p) / p) :=
            Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hy0 _) h1y
              (by rw [neg_div]; exact neg_nonpos.mpr (div_nonneg hnp.le hp0.le))
        _ = ‖y‖ ^ (-((n : ℝ) - p) / (p - 1)) := by
            rw [← Real.rpow_mul hy0.le]; congr 1
            dsimp [p']; field_simp [hp0.ne', hp1.ne']
    rw [talentiProfile_def, Real.mul_rpow hκ.le (talentiRaw_pos n p hy0.le).le]
    have hpow := Real.rpow_le_rpow (talentiRaw_pos n p hy0.le).le hraw hps_sub.le
    rw [← Real.rpow_mul hy0.le,
      show -((n : ℝ) - p) / (p - 1) * (sobolevConjugate n p - 2) =
        -((n : ℝ) - p) * (sobolevConjugate n p - 2) / (p - 1) by ring] at hpow
    calc K_V * talentiRaw n p ‖y‖ ^ (sobolevConjugate n p - 2)
        ≤ K_V * ‖y‖ ^ (-((n : ℝ) - p) * (sobolevConjugate n p - 2) / (p - 1)) :=
          mul_le_mul_of_nonneg_left hpow (by dsimp [K_V]; positivity)
      _ ≤ C₁ * ‖y‖ ^ (-((n : ℝ) - p) * (sobolevConjugate n p - 2) / (p - 1)) :=
          mul_le_mul_of_nonneg_right
            (by dsimp [C₁]; linarith [show 0 ≤ K_A * K₁ + K_A * K₂ by positivity])
            (Real.rpow_nonneg hy0.le _)

/-- **Exterior weighted radial Hardy inequality** for `C¹` functions `u ∈ L^q(ℝⁿ)` (`0 < q < ∞`):
for any `β : ℝ` with `0 < n + β - 2` and any `0 < R`,
`∫⁻_{‖y‖ > R} ‖y‖ ^ (β - 2) * |u y| ^ 2 ≤ (2 / (n + β - 2)) ^ 2 * ∫⁻_{‖y‖ > R} ‖y‖ ^ β * ‖∇u‖ ^ 2`.
Proved by raywise fundamental theorem of calculus and `lintegral_rpow_mul_lintegral_Ioi_rpow_le`. -/
theorem setLIntegral_compl_closedBall_rpow_sq_le {n : ℕ} (hn1 : 1 ≤ n)
    {β R : ℝ} (hγ : 0 < (n : ℝ) + β - 2) (hR : 0 < R)
    {q : ℝ} (hq : 0 < q) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_c1 : ContDiff ℝ 1 u) (hu_mem : MemLp u (ENNReal.ofReal q) volume) :
    ∫⁻ y in (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ,
        ENNReal.ofReal (‖y‖ ^ (β - 2) * (u y) ^ 2) ≤
      ENNReal.ofReal (2 / ((n : ℝ) + β - 2)) ^ (2 : ℝ) *
        ∫⁻ y in (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ,
          ENNReal.ofReal (‖y‖ ^ β * ‖gradient u y‖ ^ 2) := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  set γ : ℝ := (n : ℝ) + β - 2
  set S : Set E := (closedBall (0 : E) R)ᶜ
  have hS_meas : MeasurableSet S := isClosed_closedBall.measurableSet.compl
  by_cases htop : ∫⁻ y in S, ENNReal.ofReal (‖y‖ ^ β * ‖gradient u y‖ ^ 2) = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity))
      ENNReal.ofReal_ne_top).ne']
    exact le_top
  have hgrad_cont : Continuous (gradient u) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hu_c1.continuous_fderiv one_ne_zero)
  have hu_q_int : Integrable (fun y : E ↦ |u y| ^ q) volume := by
    have hi := hu_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hq.le] at hi
    exact hi.congr (ae_of_all _ fun y ↦ by dsimp only; rw [Real.norm_eq_abs])
  have hpol_q := (integrable_and_integral_eq_integral_prod_toSphere
    (fun y : E ↦ |u y| ^ q) hu_q_int).1
  have hae_θ_q : ∀ᵐ θ : sphere (0 : E) 1 ∂(volume : Measure E).toSphere,
      Integrable (fun r : Ioi (0 : ℝ) ↦ |u ((r : ℝ) • (θ : E))| ^ q)
        (Measure.volumeIoiPow (finrank ℝ E - 1)) :=
    (integrable_prod_iff hpol_q.aestronglyMeasurable).mp hpol_q |>.1
  let g_grad : E → ℝ≥0∞ := S.indicator fun y ↦ ENNReal.ofReal (‖y‖ ^ β * ‖gradient u y‖ ^ 2)
  have hg_meas : Measurable g_grad :=
    (((continuous_norm.measurable.pow_const β).mul
      (hgrad_cont.norm.pow 2).measurable).ennreal_ofReal).indicator hS_meas
  have hpol_grad : ∫⁻ y, g_grad y =
      ∫⁻ θ : sphere (0 : E) 1,
        (∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * g_grad (r • (θ : E)))
          ∂(volume : Measure E).toSphere :=
    lintegral_eq_lintegral_toSphere_lintegral_Ioi hg_meas
  have hpol_grad_lt : ∫⁻ θ : sphere (0 : E) 1,
      (∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * g_grad (r • (θ : E)))
        ∂(volume : Measure E).toSphere < ⊤ := by
    rw [← hpol_grad, lintegral_indicator hS_meas]
    exact lt_top_iff_ne_top.mpr htop
  have hθ_grad_meas : AEMeasurable (fun θ : sphere (0 : E) 1 ↦
      ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * g_grad (r • (θ : E)))
      (volume : Measure E).toSphere := by
    have hm : Measurable (Function.uncurry fun (θ : sphere (0 : E) 1) (r : ℝ) ↦
        ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * g_grad (r • (θ : E))) :=
      ((measurable_snd.pow_const _).ennreal_ofReal).mul
        (hg_meas.comp (measurable_snd.smul (measurable_subtype_coe.comp measurable_fst)))
    exact (hm.lintegral_prod_right' (ν := volume.restrict (Ioi 0))).aemeasurable
  let g_val : E → ℝ≥0∞ := S.indicator fun y ↦ ENNReal.ofReal (‖y‖ ^ (β - 2) * (u y) ^ 2)
  have hgv_meas : Measurable g_val :=
    (((continuous_norm.measurable.pow_const (β - 2)).mul
      (hu_c1.continuous.pow 2).measurable).ennreal_ofReal).indicator hS_meas
  rw [← lintegral_indicator hS_meas (fun y ↦ ENNReal.ofReal (‖y‖ ^ (β - 2) * (u y) ^ 2)),
    ← lintegral_indicator hS_meas (fun y ↦ ENNReal.ofReal (‖y‖ ^ β * ‖gradient u y‖ ^ 2)),
    show S.indicator (fun y ↦ ENNReal.ofReal (‖y‖ ^ (β - 2) * (u y) ^ 2)) = g_val from rfl,
    show S.indicator (fun y ↦ ENNReal.ofReal (‖y‖ ^ β * ‖gradient u y‖ ^ 2)) = g_grad from rfl,
    lintegral_eq_lintegral_toSphere_lintegral_Ioi hgv_meas, hpol_grad,
    ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg zero_le_two ENNReal.ofReal_ne_top)]
  refine lintegral_mono_ae ?_
  filter_upwards [hae_θ_q, ae_lt_top' hθ_grad_meas hpol_grad_lt.ne] with θ hθ_q hθ_fin
  let h_θ : ℝ → ℝ≥0∞ := (Ioi R).indicator fun s ↦ ENNReal.ofReal |⟪gradient u (s • θ.1), θ.1⟫|
  have hh_meas : Measurable h_θ :=
    (((hgrad_cont.comp (continuous_id.smul continuous_const)).inner
      continuous_const).abs.measurable.ennreal_ofReal).indicator measurableSet_Ioi
  have hrhs_ray_eq :
      (∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal s ^ (2 + γ - 1) * h_θ s ^ (2 : ℝ)) ≤
      ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * g_grad (r • (θ : E)) := by
    refine setLIntegral_mono' measurableSet_Ioi fun s hs ↦ ?_
    have hs0 : 0 < s := hs
    by_cases hsR : R < s
    · have hmem : s • θ.1 ∈ S := by
        rw [mem_compl_iff, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs0.le,
          norm_eq_of_mem_sphere θ, mul_one]
        exact not_le.mpr hsR
      have hrmem : s ∈ Ioi R := hsR
      dsimp only [h_θ, g_grad]
      rw [indicator_of_mem hrmem, indicator_of_mem hmem, norm_smul, Real.norm_of_nonneg hs0.le,
        norm_eq_of_mem_sphere θ, mul_one, ENNReal.ofReal_rpow_of_pos hs0,
        ENNReal.rpow_two (ENNReal.ofReal |⟪gradient u (s • θ.1), θ.1⟫|),
        ← ENNReal.ofReal_pow (abs_nonneg _) 2,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hs0.le _),
        ← ENNReal.ofReal_mul (pow_nonneg hs0.le _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow_eq : s ^ (2 + γ - 1) = s ^ (finrank ℝ E - 1) * s ^ β := by
        rw [finrank_euclideanSpace_fin, ← Real.rpow_natCast, Nat.cast_sub hn1, Nat.cast_one,
          ← Real.rpow_add hs0]
        congr 1; dsimp [γ]; ring
      have hcs : |⟪gradient u (s • θ.1), θ.1⟫| ^ 2 ≤ ‖gradient u (s • θ.1)‖ ^ 2 := by
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        calc |⟪gradient u (s • θ.1), θ.1⟫|
            ≤ ‖gradient u (s • θ.1)‖ * ‖θ.1‖ := abs_real_inner_le_norm _ _
          _ = ‖gradient u (s • θ.1)‖ := by rw [norm_eq_of_mem_sphere θ, mul_one]
      rw [hpow_eq, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hcs (Real.rpow_nonneg hs0.le _)) (pow_nonneg hs0.le _)
    · have hnot : s ∉ Ioi R := hsR
      simp only [h_θ, indicator_of_notMem hnot, ENNReal.zero_rpow_of_pos two_pos, mul_zero, zero_le]
  -- Show `|u(r • θ)| ≤ ∫_r^∞ |∂_r u(s • θ)| ds` for all `r > R` via Cauchy–Schwarz and `L^q` decay.
  have hderiv_int : IntegrableOn (fun s : ℝ ↦ |⟪gradient u (s • θ.1), θ.1⟫|) (Ioi R) volume := by
    have hmeas_d : AEStronglyMeasurable (fun s : ℝ ↦ |⟪gradient u (s • θ.1), θ.1⟫|)
        (volume.restrict (Ioi R)) :=
      (((hgrad_cont.comp (continuous_id.smul continuous_const)).inner
        continuous_const).abs).aestronglyMeasurable
    refine ⟨hmeas_d, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ abs_nonneg _)]
    -- Use `(a)^1 ≤ (s^{-(2+γ-1)} + s^{2+γ-1} a^2) / 2` on `s > R`.
    have hexp_gt1 : 1 < 2 + γ - 1 := by linarith
    have hint_neg : ∫⁻ s in Ioi R, ENNReal.ofReal (s ^ (-(2 + γ - 1))) < ⊤ := by
      have hi := integrableOn_Ioi_rpow_of_lt (by linarith : -(2 + γ - 1) < -1) hR
      rw [← ofReal_integral_eq_lintegral_ofReal hi
        (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
          Real.rpow_nonneg (hR.trans hs).le _)]
      exact ENNReal.ofReal_lt_top
    have hint_sq : ∫⁻ s in Ioi R,
        ENNReal.ofReal (s ^ (2 + γ - 1) * |⟪gradient u (s • θ.1), θ.1⟫| ^ 2) < ⊤ := by
      calc ∫⁻ s in Ioi R, ENNReal.ofReal (s ^ (2 + γ - 1) * |⟪gradient u (s • θ.1), θ.1⟫| ^ 2)
          ≤ ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s ^ (2 + γ - 1) * h_θ s ^ (2 : ℝ) := by
            rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
            refine lintegral_mono fun s ↦ ?_
            by_cases hsR : s ∈ Ioi R
            · have hs0 : 0 < s := hR.trans hsR
              have hso : s ∈ Ioi (0 : ℝ) := hs0
              dsimp only [h_θ]
              rw [indicator_of_mem hsR, indicator_of_mem hso, indicator_of_mem hsR,
                ENNReal.ofReal_rpow_of_pos hs0, ENNReal.rpow_two,
                ← ENNReal.ofReal_pow (abs_nonneg _) 2,
                ← ENNReal.ofReal_mul (Real.rpow_nonneg hs0.le _)]
            · simp [indicator_of_notMem hsR]
        _ ≤ _ := hrhs_ray_eq
        _ < ⊤ := hθ_fin
    have hpt_amgm : ∀ s ∈ Ioi R,
        ENNReal.ofReal |⟪gradient u (s • θ.1), θ.1⟫| ≤
          ENNReal.ofReal (s ^ (-(2 + γ - 1))) +
            ENNReal.ofReal (s ^ (2 + γ - 1) * |⟪gradient u (s • θ.1), θ.1⟫| ^ 2) := fun s hs ↦ by
      have hs0 : 0 < s := hR.trans hs
      rw [← ENNReal.ofReal_add (Real.rpow_nonneg hs0.le _) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      set a := s ^ (-(2 + γ - 1) / 2)
      set b := s ^ ((2 + γ - 1) / 2) * |⟪gradient u (s • θ.1), θ.1⟫|
      have hab : a * b = |⟪gradient u (s • θ.1), θ.1⟫| := by
        dsimp [a, b]
        rw [← mul_assoc, ← Real.rpow_add hs0, show -(2 + γ - 1) / 2 + (2 + γ - 1) / 2 = 0 by ring,
          Real.rpow_zero, one_mul]
      have ha2 : a ^ 2 = s ^ (-(2 + γ - 1)) := by
        dsimp [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; congr 1; push_cast; ring
      have hb2 : b ^ 2 = s ^ (2 + γ - 1) * |⟪gradient u (s • θ.1), θ.1⟫| ^ 2 := by
        dsimp [b]; rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hs0.le]
        congr 2; push_cast; ring
      nlinarith [sq_nonneg (a - b), hab, ha2, hb2]
    calc ∫⁻ s in Ioi R, ENNReal.ofReal |⟪gradient u (s • θ.1), θ.1⟫|
        ≤ ∫⁻ s in Ioi R, (ENNReal.ofReal (s ^ (-(2 + γ - 1))) +
            ENNReal.ofReal (s ^ (2 + γ - 1) * |⟪gradient u (s • θ.1), θ.1⟫| ^ 2)) :=
          setLIntegral_mono' measurableSet_Ioi hpt_amgm
      _ = (∫⁻ s in Ioi R, ENNReal.ofReal (s ^ (-(2 + γ - 1)))) +
            ∫⁻ s in Ioi R, ENNReal.ofReal (s ^ (2 + γ - 1) * |⟪gradient u (s • θ.1), θ.1⟫| ^ 2) :=
          lintegral_add_left ((measurable_id.pow_const _).ennreal_ofReal) _
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hint_neg, hint_sq⟩
  -- Pointwise ray bound `|u(r • θ)| ≤ ∫_{Ioi r} |∂_r u|` for `r > R`.
  have hray_bound : ∀ r : ℝ, R < r →
      ENNReal.ofReal |u (r • θ.1)| ≤ ∫⁻ s in Ioi r, h_θ s := by
    intro r hr
    have hsub_int : IntegrableOn (fun s : ℝ ↦ ⟪gradient u (s • θ.1), θ.1⟫) (Ioi r) volume := by
      have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ ⟪gradient u (s • θ.1), θ.1⟫)
          (volume.restrict (Ioi r)) :=
        ((hgrad_cont.comp (continuous_id.smul continuous_const)).inner
          continuous_const).aestronglyMeasurable
      exact (hderiv_int.mono_set (Ioi_subset_Ioi hr.le)).mono' hmeas (ae_of_all _ fun s ↦ by
        rw [Real.norm_eq_abs])
    -- By FTC on `[r, M]`, `u(M • θ) - u(r • θ) = ∫_r^M ∂_s u(s • θ)`.
    have hftc_M : ∀ M : ℝ, r ≤ M →
        u (M • θ.1) - u (r • θ.1) = ∫ s in Ioc r M, ⟪gradient u (s • θ.1), θ.1⟫ := fun M hrM ↦ by
      have hd : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ u (t • θ.1)) ⟪gradient u (s • θ.1), θ.1⟫ s :=
        fun s ↦ by
          have h1 := ((hu_c1.differentiable one_ne_zero (s • θ.1)).hasFDerivAt.comp s
            ((hasDerivAt_id s).smul_const θ.1))
          refine h1.hasDerivAt.congr_deriv ?_
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul,
            ← toDual_gradient, InnerProductSpace.toDual_apply_apply]
          simp
      have hcont_d : Continuous (fun s : ℝ ↦ ⟪gradient u (s • θ.1), θ.1⟫) :=
        (hgrad_cont.comp (continuous_id.smul continuous_const)).inner continuous_const
      rw [← intervalIntegral.integral_of_le hrM]
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
        (hcont_d.intervalIntegrable r M)).symm
    have hlim_int : Tendsto (fun M : ℝ ↦ ∫ s in Ioc r M, ⟪gradient u (s • θ.1), θ.1⟫)
        atTop (𝓝 (∫ s in Ioi r, ⟪gradient u (s • θ.1), θ.1⟫)) :=
      intervalIntegral_tendsto_integral_Ioi r hsub_int tendsto_id
        |>.congr' (eventually_ge_atTop r |>.mono fun M hrM ↦ intervalIntegral.integral_of_le hrM)
    have hlim_u : Tendsto (fun M : ℝ ↦ u (M • θ.1)) atTop (𝓝 (u (r • θ.1) +
        ∫ s in Ioi r, ⟪gradient u (s • θ.1), θ.1⟫)) := by
      have h := hlim_int.const_add (u (r • θ.1))
      refine h.congr' (eventually_ge_atTop r |>.mono fun M hrM ↦ ?_)
      linarith [hftc_M M hrM]
    set L_inf := u (r • θ.1) + ∫ s in Ioi r, ⟪gradient u (s • θ.1), θ.1⟫
    -- Show `L_inf = 0` from `hθ_q : Integrable (fun t ↦ |u(t • θ)|^q) (volumeIoiPow (n-1))`.
    have hL_zero : L_inf = 0 := by
      by_contra hne
      have habs_pos : 0 < |L_inf| / 2 := half_pos (abs_pos.mpr hne)
      have hlim_abs : Tendsto (fun M : ℝ ↦ |u (M • θ.1)|) atTop (𝓝 |L_inf|) := hlim_u.abs
      obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
        (hlim_abs.eventually (Ioi_mem_nhds (show |L_inf| / 2 < |L_inf| by linarith)))
      set M₁ := max M₀ 1
      have hM₁_pos : 0 < M₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
      have hq_int_real : IntegrableOn (fun s : ℝ ↦ s ^ (finrank ℝ E - 1) * |u (s • θ.1)| ^ q)
          (Ioi 0) volume := by
        have h1 := hθ_q
        rw [Measure.volumeIoiPow, integrable_withDensity_iff_integrable_smul₀' (by fun_prop)
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h1
        rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioi]
        exact h1.congr (ae_of_all _ fun t ↦ by
          simp [ENNReal.toReal_ofReal (pow_nonneg t.2.le _), smul_eq_mul])
      have hsub_M₁ : IntegrableOn (fun s : ℝ ↦ s ^ (finrank ℝ E - 1) * |u (s • θ.1)| ^ q)
          (Ioi M₁) volume := hq_int_real.mono_set (Ioi_subset_Ioi hM₁_pos.le)
      have hconst_int : IntegrableOn (fun _ : ℝ ↦ (|L_inf| / 2) ^ q) (Ioi M₁) volume := by
        refine hsub_M₁.mono' aestronglyMeasurable_const
          (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_)
        have hs1 : 1 ≤ s := (le_max_right M₀ 1).trans hs.le
        have hs_M0 : M₀ ≤ s := (le_max_left M₀ 1).trans hs.le
        have hu_ge : |L_inf| / 2 ≤ |u (s • θ.1)| := (hM₀ s hs_M0).le
        rw [Real.norm_of_nonneg (by positivity)]
        calc (|L_inf| / 2) ^ q ≤ |u (s • θ.1)| ^ q := Real.rpow_le_rpow (by positivity) hu_ge hq.le
          _ = 1 * |u (s • θ.1)| ^ q := (one_mul _).symm
          _ ≤ s ^ (finrank ℝ E - 1) * |u (s • θ.1)| ^ q :=
              mul_le_mul_of_nonneg_right (one_le_pow₀ hs1) (by positivity)
      have hvol_inf : volume (Ioi M₁) = ⊤ := Real.volume_Ioi
      have hfin := hconst_int.2
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ by positivity),
        setLIntegral_const, hvol_inf,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos habs_pos q)).ne'] at hfin
      exact lt_irrefl ⊤ hfin
    have hu_eq : u (r • θ.1) = -∫ s in Ioi r, ⟪gradient u (s • θ.1), θ.1⟫ := by
      dsimp [L_inf] at hL_zero; linarith
    have habs_le : |u (r • θ.1)| ≤ ∫ s in Ioi r, |⟪gradient u (s • θ.1), θ.1⟫| := by
      rw [hu_eq, abs_neg]
      exact (abs_integral_le_integral_abs).trans
        (integral_mono hsub_int.abs (hderiv_int.mono_set (Ioi_subset_Ioi hr.le)) fun _ ↦ le_rfl)
    calc ENNReal.ofReal |u (r • θ.1)|
        ≤ ENNReal.ofReal (∫ s in Ioi r, |⟪gradient u (s • θ.1), θ.1⟫|) :=
          ENNReal.ofReal_le_ofReal habs_le
      _ = ∫⁻ s in Ioi r, ENNReal.ofReal |⟪gradient u (s • θ.1), θ.1⟫| :=
          ofReal_integral_eq_lintegral_ofReal (hderiv_int.mono_set (Ioi_subset_Ioi hr.le))
            (ae_of_all _ fun _ ↦ abs_nonneg _)
      _ = ∫⁻ s in Ioi r, h_θ s :=
          setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
            dsimp [h_θ]; rw [indicator_of_mem (hr.trans hs)]
  -- Apply `lintegral_rpow_mul_lintegral_Ioi_rpow_le` with `p = 2` and `r = γ > 0`.
  have hhardy := MeasureTheory.lintegral_rpow_mul_lintegral_Ioi_rpow_le (p := 2) (r := γ)
    one_le_two hγ hh_meas
  have hlhs_ray_le :
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * g_val (r • θ.1) ≤
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r ^ (γ - 1) * (∫⁻ s in Ioi r, h_θ s) ^ (2 : ℝ) := by
    refine setLIntegral_mono' measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : 0 < r := hr
    by_cases hrR : R < r
    · have hmem : r • θ.1 ∈ S := by
        rw [mem_compl_iff, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr0.le,
          norm_eq_of_mem_sphere θ, mul_one]
        exact not_le.mpr hrR
      dsimp only [g_val]
      rw [indicator_of_mem hmem, norm_smul, Real.norm_of_nonneg hr0.le,
        norm_eq_of_mem_sphere θ, mul_one, ← ENNReal.ofReal_mul (pow_nonneg hr0.le _)]
      have hpow_eq : r ^ (finrank ℝ E - 1) * (r ^ (β - 2) * u (r • θ.1) ^ 2) =
          r ^ (γ - 1) * |u (r • θ.1)| ^ 2 := by
        rw [finrank_euclideanSpace_fin, ← Real.rpow_natCast, Nat.cast_sub hn1, Nat.cast_one,
          ← mul_assoc, ← Real.rpow_add hr0, sq_abs]
        congr 2; dsimp [γ]; ring
      rw [hpow_eq, ENNReal.ofReal_mul (Real.rpow_nonneg hr0.le _),
        ← ENNReal.ofReal_rpow_of_pos hr0, ENNReal.ofReal_pow (abs_nonneg _) 2,
        ← ENNReal.rpow_two]
      gcongr
      exact hray_bound r hrR
    · have hnot : r • θ.1 ∉ S := by
        rw [mem_compl_iff, not_not, mem_closedBall_zero_iff, norm_smul,
          Real.norm_of_nonneg hr0.le, norm_eq_of_mem_sphere θ, mul_one]
        exact not_lt.mp hrR
      simp only [g_val, indicator_of_notMem hnot, mul_zero, zero_le]
  exact hlhs_ray_le.trans (hhardy.trans (mul_le_mul_of_nonneg_left hrhs_ray_eq (by positivity)))

/-- **Interior weighted radial Hardy inequality** for compactly supported `C¹` functions
`u : ℝⁿ → ℝ`: for any `β : ℝ` with `0 < n + β - 2`,
`∫⁻ y, ‖y‖ ^ (β - 2) * |u y| ^ 2 ≤ (2 / (n + β - 2)) ^ 2 * ∫⁻ y, ‖y‖ ^ β * ‖∇u y‖ ^ 2`.
Proved by polar coordinates and raywise integration by parts on `[ε, M]` as `ε → 0⁺`. -/
theorem lintegral_rpow_sq_le_of_compactSupport {n : ℕ} (hn1 : 1 ≤ n)
    {β : ℝ} (hγ : 0 < (n : ℝ) + β - 2) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_c1 : ContDiff ℝ 1 u) (hu_supp : HasCompactSupport u) :
    ∫⁻ y : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (‖y‖ ^ (β - 2) * (u y) ^ 2) ≤
      ENNReal.ofReal (2 / ((n : ℝ) + β - 2)) ^ (2 : ℝ) *
        ∫⁻ y : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (‖y‖ ^ β * ‖gradient u y‖ ^ 2) := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  set γ : ℝ := (n : ℝ) + β - 2
  by_cases htop : ∫⁻ y : E, ENNReal.ofReal (‖y‖ ^ β * ‖gradient u y‖ ^ 2) = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity))
      ENNReal.ofReal_ne_top).ne']
    exact le_top
  have hgrad_cont : Continuous (gradient u) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hu_c1.continuous_fderiv one_ne_zero)
  obtain ⟨R₀, hR₀_pos, hR₀_supp⟩ := hu_supp.isBounded.exists_pos_norm_lt
  set M := R₀ + 1
  have hM_pos : 0 < M := by positivity
  have hu_zero_gt : ∀ y : E, R₀ < ‖y‖ → u y = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport fun hts ↦ (hR₀_supp y hts).not_ge hy.le
  let g_val : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (‖y‖ ^ (β - 2) * (u y) ^ 2)
  let g_grad : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (‖y‖ ^ β * ‖gradient u y‖ ^ 2)
  have hgv_meas : Measurable g_val :=
    ((continuous_norm.measurable.pow_const (β - 2)).mul
      (hu_c1.continuous.pow 2).measurable).ennreal_ofReal
  have hgg_meas : Measurable g_grad :=
    ((continuous_norm.measurable.pow_const β).mul
      (hgrad_cont.norm.pow 2).measurable).ennreal_ofReal
  have hpol_grad := lintegral_eq_lintegral_toSphere_lintegral_Ioi (μ := volume) hgg_meas
  have hpol_grad_lt : ∫⁻ θ : sphere (0 : E) 1,
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * g_grad (r • θ.1))
        ∂(volume : Measure E).toSphere < ⊤ :=
    hpol_grad ▸ lt_top_iff_ne_top.mpr htop
  have hθ_grad_meas : AEMeasurable (fun θ : sphere (0 : E) 1 ↦
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * g_grad (r • θ.1))
      (volume : Measure E).toSphere := by
    have hm : Measurable (Function.uncurry fun (θ : sphere (0 : E) 1) (r : ℝ) ↦
        ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * g_grad (r • θ.1)) :=
      ((measurable_snd.pow_const _).ennreal_ofReal).mul
        (hgg_meas.comp (measurable_snd.smul (measurable_subtype_coe.comp measurable_fst)))
    exact (hm.lintegral_prod_right' (ν := volume.restrict (Ioi 0))).aemeasurable
  rw [lintegral_eq_lintegral_toSphere_lintegral_Ioi (μ := volume) hgv_meas, hpol_grad,
    ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg zero_le_two ENNReal.ofReal_ne_top)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_lt_top' hθ_grad_meas hpol_grad_lt.ne] with θ hθ_fin
  -- On `[ε, M]`, `d/dr (r^γ * u(r • θ)^2) = γ * r^{γ-1} * u^2 + 2 * r^γ * u * ∂_r u`.
  -- Since `u(M • θ) = 0` and `r^γ * u(r • θ)^2 ≥ 0`, `γ ∫_ε^M r^{γ-1} u^2 ≤ -2 ∫_ε^M r^γ u ∂_r u`.
  obtain ⟨B_u, _, hB_u⟩ := (hu_c1.of_le le_rfl).exists_abs_le_and_norm_gradient_le hu_supp
  set I_grad : ℝ := (∫⁻ r in Ioi (0 : ℝ),
    ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * g_grad (r • θ.1)).toReal
  have hI_grad_nn : 0 ≤ I_grad := ENNReal.toReal_nonneg
  have hI_grad_ofReal : ENNReal.ofReal I_grad =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * g_grad (r • θ.1) :=
    ENNReal.ofReal_toReal hθ_fin.ne
  -- Show `∫_0^M r^{γ-1} u(r•θ)^2 ≤ (2 / γ)^2 * I_grad` via IBP on `[ε, M]` and `ε → 0⁺`.
  have hval_int_M : IntegrableOn (fun r : ℝ ↦ r ^ (γ - 1) * (u (r • θ.1)) ^ 2) (Ioo 0 M) := by
    have hpow_int : IntegrableOn (fun r : ℝ ↦ B_u ^ 2 * r ^ (γ - 1)) (Ioo 0 M) :=
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < γ - 1)).1.mono_set
        Ioo_subset_Ioc_self).const_mul (B_u ^ 2)
    have hmeas_val : AEStronglyMeasurable (fun r : ℝ ↦ r ^ (γ - 1) * (u (r • θ.1)) ^ 2)
        (volume.restrict (Ioo 0 M)) :=
      ((measurable_id.pow_const (γ - 1)).mul
        ((hu_c1.continuous.comp
          (continuous_id.smul continuous_const)).pow 2).measurable).aestronglyMeasurable
    refine hpow_int.mono' hmeas_val
      (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr.1.le _) (sq_nonneg _)), mul_comm]
    exact mul_le_mul_of_nonneg_right
      (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB_u.1 _) 2)
      (Real.rpow_nonneg hr.1.le _)
  have hI_val_eq : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * g_val (r • θ.1) =
      ENNReal.ofReal (∫ r in Ioo 0 M, r ^ (γ - 1) * (u (r • θ.1)) ^ 2) := by
    have hcongr_ioi :
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * g_val (r • θ.1) =
        ∫⁻ r in Ioo 0 M, ENNReal.ofReal (r ^ (γ - 1) * (u (r • θ.1)) ^ 2) := by
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr (fun r ↦ ?_)
      by_cases hr0 : 0 < r
      · by_cases hrM : r < M
        · have hmem1 : r ∈ Ioi (0 : ℝ) := hr0
          have hmem2 : r ∈ Ioo (0 : ℝ) M := ⟨hr0, hrM⟩
          rw [indicator_of_mem hmem1, indicator_of_mem hmem2]
          dsimp only [g_val]
          rw [norm_smul, Real.norm_of_nonneg hr0.le, norm_eq_of_mem_sphere θ, mul_one,
            ← ENNReal.ofReal_mul (pow_nonneg hr0.le _)]
          congr 1
          rw [finrank_euclideanSpace_fin, ← Real.rpow_natCast, Nat.cast_sub hn1, Nat.cast_one,
            ← mul_assoc, ← Real.rpow_add hr0]
          congr 2; dsimp [γ]; ring
        · have hrR0 : R₀ < r := by linarith
          have hu0 : u (r • θ.1) = 0 := hu_zero_gt (r • θ.1) (by
            rwa [norm_smul, Real.norm_of_nonneg hr0.le, norm_eq_of_mem_sphere θ, mul_one])
          have hnot2 : r ∉ Ioo (0 : ℝ) M := fun h ↦ hrM h.2
          rw [indicator_of_notMem hnot2]
          by_cases hmem1 : r ∈ Ioi (0 : ℝ)
          · rw [indicator_of_mem hmem1]; dsimp [g_val]; simp [hu0]
          · rw [indicator_of_notMem hmem1]
      · have hnot1 : r ∉ Ioi (0 : ℝ) := hr0
        have hnot2 : r ∉ Ioo (0 : ℝ) M := fun h ↦ hr0 h.1
        rw [indicator_of_notMem hnot1, indicator_of_notMem hnot2]
    rw [hcongr_ioi]
    exact (ofReal_integral_eq_lintegral_ofReal hval_int_M
      (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦
        mul_nonneg (Real.rpow_nonneg hr.1.le _) (sq_nonneg _))).symm
  have hrad_int_M : IntegrableOn (fun r : ℝ ↦ r ^ (γ + 1) * ⟪gradient u (r • θ.1), θ.1⟫ ^ 2)
      (Ioo 0 M) := by
    have hmeas_g : AEStronglyMeasurable (fun r : ℝ ↦ r ^ (γ + 1) * ⟪gradient u (r • θ.1), θ.1⟫ ^ 2)
        (volume.restrict (Ioo 0 M)) :=
      ((measurable_id.pow_const (γ + 1)).mul
        (((hgrad_cont.comp (continuous_id.smul continuous_const)).inner
          continuous_const).pow 2).measurable).aestronglyMeasurable
    refine ⟨hmeas_g, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦
      mul_nonneg (Real.rpow_nonneg hr.1.le _) (sq_nonneg _))]
    calc ∫⁻ r in Ioo 0 M, ENNReal.ofReal (r ^ (γ + 1) * ⟪gradient u (r • θ.1), θ.1⟫ ^ 2)
        ≤ ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * g_grad (r • θ.1) := by
          rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
          refine lintegral_mono fun r ↦ ?_
          by_cases hr_mem : r ∈ Ioo (0 : ℝ) M
          · have hr0 : 0 < r := hr_mem.1
            have hr_ioi : r ∈ Ioi (0 : ℝ) := hr0
            rw [indicator_of_mem hr_mem, indicator_of_mem hr_ioi]
            dsimp only [g_grad]
            rw [norm_smul, Real.norm_of_nonneg hr0.le, norm_eq_of_mem_sphere θ, mul_one,
              ← ENNReal.ofReal_mul (pow_nonneg hr0.le _)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hpow_eq : r ^ (γ + 1) = r ^ (finrank ℝ E - 1) * r ^ β := by
              rw [finrank_euclideanSpace_fin, ← Real.rpow_natCast, Nat.cast_sub hn1, Nat.cast_one,
                ← Real.rpow_add hr0]
              congr 1; dsimp [γ]; ring
            have hcs : ⟪gradient u (r • θ.1), θ.1⟫ ^ 2 ≤ ‖gradient u (r • θ.1)‖ ^ 2 := by
              rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
              calc |⟪gradient u (r • θ.1), θ.1⟫|
                  ≤ ‖gradient u (r • θ.1)‖ * ‖θ.1‖ := abs_real_inner_le_norm _ _
                _ = ‖gradient u (r • θ.1)‖ := by rw [norm_eq_of_mem_sphere θ, mul_one]
            rw [hpow_eq, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hcs (Real.rpow_nonneg hr0.le _))
              (pow_nonneg hr0.le _)
          · rw [indicator_of_notMem hr_mem]; exact zero_le
      _ < ⊤ := hθ_fin
  have hrad_le_Igrad : ∫ r in Ioo 0 M, r ^ (γ + 1) * ⟪gradient u (r • θ.1), θ.1⟫ ^ 2 ≤ I_grad := by
    rw [← ENNReal.ofReal_le_ofReal_iff hI_grad_nn]
    rw [ofReal_integral_eq_lintegral_ofReal hrad_int_M
      (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦
        mul_nonneg (Real.rpow_nonneg hr.1.le _) (sq_nonneg _)), hI_grad_ofReal,
      ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_mono fun r ↦ ?_
    by_cases hr_mem : r ∈ Ioo (0 : ℝ) M
    · have hr0 : 0 < r := hr_mem.1
      rw [indicator_of_mem hr_mem, indicator_of_mem (hr0 : r ∈ Ioi (0 : ℝ))]
      dsimp only [g_grad]
      rw [norm_smul, Real.norm_of_nonneg hr0.le, norm_eq_of_mem_sphere θ, mul_one,
        ← ENNReal.ofReal_mul (pow_nonneg hr0.le _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow_eq : r ^ (γ + 1) = r ^ (finrank ℝ E - 1) * r ^ β := by
        rw [finrank_euclideanSpace_fin, ← Real.rpow_natCast, Nat.cast_sub hn1, Nat.cast_one,
          ← Real.rpow_add hr0]
        congr 1; dsimp [γ]; ring
      have hcs : ⟪gradient u (r • θ.1), θ.1⟫ ^ 2 ≤ ‖gradient u (r • θ.1)‖ ^ 2 := by
        rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        calc |⟪gradient u (r • θ.1), θ.1⟫|
            ≤ ‖gradient u (r • θ.1)‖ * ‖θ.1‖ := abs_real_inner_le_norm _ _
          _ = ‖gradient u (r • θ.1)‖ := by rw [norm_eq_of_mem_sphere θ, mul_one]
      rw [hpow_eq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs (Real.rpow_nonneg hr0.le _))
        (pow_nonneg hr0.le _)
    · rw [indicator_of_notMem hr_mem]; exact zero_le
  -- Now prove `∫ r in Ioo 0 M, r ^ (γ - 1) * (u (r • θ.1)) ^ 2 ≤ (2 / γ) ^ 2 * I_grad`.
  set I_val : ℝ := ∫ r in Ioo 0 M, r ^ (γ - 1) * (u (r • θ.1)) ^ 2
  set I_rad : ℝ := ∫ r in Ioo 0 M, r ^ (γ + 1) * ⟪gradient u (r • θ.1), θ.1⟫ ^ 2
  have hI_val_nn : 0 ≤ I_val :=
    setIntegral_nonneg measurableSet_Ioo fun r hr ↦
      mul_nonneg (Real.rpow_nonneg hr.1.le _) (sq_nonneg _)
  have hI_rad_nn : 0 ≤ I_rad :=
    setIntegral_nonneg measurableSet_Ioo fun r hr ↦
      mul_nonneg (Real.rpow_nonneg hr.1.le _) (sq_nonneg _)
  -- On `[ε, M]` for `0 < ε < M`, FTC on `r ^ γ * u(r • θ)^2` gives:
  -- `γ * ∫_ε^M r^{γ-1} u^2 + 2 * ∫_ε^M r^γ u ∂_r u = -ε^γ u(ε • θ)^2 ≤ 0`.
  have h_eps_bound : ∀ ε : ℝ, 0 < ε → ε < M →
      γ * (∫ r in Ioc ε M, r ^ (γ - 1) * (u (r • θ.1)) ^ 2) ≤
        2 * (∫ r in Ioc ε M, (r ^ ((γ - 1) / 2) * |u (r • θ.1)|) *
          (r ^ ((γ + 1) / 2) * |⟪gradient u (r • θ.1), θ.1⟫|)) := by
    intro ε hε hεM
    have hderiv_r : ∀ r ∈ uIcc ε M,
        HasDerivAt (fun s : ℝ ↦ s ^ γ * (u (s • θ.1)) ^ 2)
          (γ * r ^ (γ - 1) * (u (r • θ.1)) ^ 2 +
            2 * r ^ γ * u (r • θ.1) * ⟪gradient u (r • θ.1), θ.1⟫) r := fun r hr ↦ by
      rw [uIcc_of_le hεM.le] at hr
      have hr0 : 0 < r := hε.trans_le hr.1
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ γ) (γ * r ^ (γ - 1)) r :=
        Real.hasDerivAt_rpow_const (Or.inl hr0.ne')
      have h2 : HasDerivAt (fun s : ℝ ↦ u (s • θ.1)) ⟪gradient u (r • θ.1), θ.1⟫ r := by
        have hcomp := (hu_c1.differentiable one_ne_zero (r • θ.1)).hasFDerivAt.comp r
          ((hasDerivAt_id r).smul_const θ.1)
        refine hcomp.hasDerivAt.congr_deriv ?_
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul,
          ← toDual_gradient, InnerProductSpace.toDual_apply_apply]
        simp
      have h3 : HasDerivAt (fun s : ℝ ↦ (u (s • θ.1)) ^ 2)
          (2 * u (r • θ.1) * ⟪gradient u (r • θ.1), θ.1⟫) r := by
        have hp2 := h2.pow 2
        simp only [Nat.cast_ofNat] at hp2
        exact hp2.congr_deriv (by ring)
      exact (h1.mul h3).congr_deriv (by ring)
    have hcont1 : ContinuousOn (fun r : ℝ ↦ γ * r ^ (γ - 1) * (u (r • θ.1)) ^ 2) (Icc ε M) :=
      (continuousOn_const.mul (continuousOn_id.rpow_const fun r (hr : r ∈ Icc ε M) ↦
        Or.inl (hε.trans_le hr.1).ne')).mul
        ((hu_c1.continuous.comp (continuous_id.smul continuous_const)).pow 2).continuousOn
    have hcont2 : ContinuousOn
        (fun r : ℝ ↦ 2 * r ^ γ * u (r • θ.1) * ⟪gradient u (r • θ.1), θ.1⟫) (Icc ε M) :=
      (((continuousOn_const.mul (continuousOn_id.rpow_const fun r (hr : r ∈ Icc ε M) ↦
        Or.inl (hε.trans_le hr.1).ne')).mul
        (hu_c1.continuous.comp (continuous_id.smul continuous_const)).continuousOn).mul
        (((hgrad_cont.comp (continuous_id.smul continuous_const)).inner
          continuous_const).continuousOn))
    have hint_sum : IntervalIntegrable
        (fun r : ℝ ↦ γ * r ^ (γ - 1) * (u (r • θ.1)) ^ 2 +
          2 * r ^ γ * u (r • θ.1) * ⟪gradient u (r • θ.1), θ.1⟫) volume ε M :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hεM.le).mpr
        (hcont1.add hcont2).integrableOn_Icc
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_r hint_sum
    have huM : u (M • θ.1) = 0 := hu_zero_gt (M • θ.1) (by
      rw [norm_smul, Real.norm_of_nonneg hM_pos.le, norm_eq_of_mem_sphere θ, mul_one]; linarith)
    rw [huM, zero_pow two_ne_zero, mul_zero, zero_sub,
      intervalIntegral.integral_add
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hεM.le).mpr hcont1.integrableOn_Icc)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hεM.le).mpr hcont2.integrableOn_Icc),
      intervalIntegral.integral_of_le hεM.le, intervalIntegral.integral_of_le hεM.le] at hftc
    have heps_nn : 0 ≤ ε ^ γ * (u (ε • θ.1)) ^ 2 :=
      mul_nonneg (Real.rpow_nonneg hε.le _) (sq_nonneg _)
    have hrew1 : ∫ r in Ioc ε M, γ * r ^ (γ - 1) * (u (r • θ.1)) ^ 2 =
        γ * ∫ r in Ioc ε M, r ^ (γ - 1) * (u (r • θ.1)) ^ 2 := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ by ring
    have h2_le : -∫ r in Ioc ε M, 2 * r ^ γ * u (r • θ.1) * ⟪gradient u (r • θ.1), θ.1⟫ ≤
        2 * ∫ r in Ioc ε M, (r ^ ((γ - 1) / 2) * |u (r • θ.1)|) *
          (r ^ ((γ + 1) / 2) * |⟪gradient u (r • θ.1), θ.1⟫|) := by
      have hint_rhs : IntegrableOn
          (fun r : ℝ ↦ (r ^ ((γ - 1) / 2) * |u (r • θ.1)|) *
            (r ^ ((γ + 1) / 2) * |⟪gradient u (r • θ.1), θ.1⟫|)) (Ioc ε M) := by
        have hc : ContinuousOn (fun r : ℝ ↦ (r ^ ((γ - 1) / 2) * |u (r • θ.1)|) *
            (r ^ ((γ + 1) / 2) * |⟪gradient u (r • θ.1), θ.1⟫|)) (Icc ε M) :=
          ((continuousOn_id.rpow_const fun r (hr : r ∈ Icc ε M) ↦
            Or.inl (hε.trans_le hr.1).ne').mul
            (hu_c1.continuous.comp (continuous_id.smul continuous_const)).abs.continuousOn).mul
            ((continuousOn_id.rpow_const fun r (hr : r ∈ Icc ε M) ↦
              Or.inl (hε.trans_le hr.1).ne').mul
            (((hgrad_cont.comp (continuous_id.smul continuous_const)).inner
              continuous_const).abs.continuousOn))
        exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      rw [← integral_const_mul]
      calc -∫ r in Ioc ε M, 2 * r ^ γ * u (r • θ.1) * ⟪gradient u (r • θ.1), θ.1⟫
          ≤ |∫ r in Ioc ε M, 2 * r ^ γ * u (r • θ.1) * ⟪gradient u (r • θ.1), θ.1⟫| :=
            neg_le_abs _
        _ ≤ ∫ r in Ioc ε M, |2 * r ^ γ * u (r • θ.1) * ⟪gradient u (r • θ.1), θ.1⟫| :=
            abs_integral_le_integral_abs
        _ = ∫ r in Ioc ε M, 2 * ((r ^ ((γ - 1) / 2) * |u (r • θ.1)|) *
              (r ^ ((γ + 1) / 2) * |⟪gradient u (r • θ.1), θ.1⟫|)) := by
            refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
            have hr0 : 0 < r := hε.trans_le hr.1.le
            have hpow : r ^ ((γ - 1) / 2) * r ^ ((γ + 1) / 2) = r ^ γ := by
              rw [← Real.rpow_add hr0]; congr 1; ring
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos,
              abs_of_pos (Real.rpow_pos_of_pos hr0 γ)]
            linear_combination 2 * |u (r • θ.1)| * |⟪gradient u (r • θ.1), θ.1⟫| * hpow.symm
    linarith
  have h_cs_eps : ∀ ε : ℝ, 0 < ε → ε < M →
      γ * (∫ r in Ioc ε M, r ^ (γ - 1) * (u (r • θ.1)) ^ 2) ≤
        2 * Real.sqrt I_val * Real.sqrt I_rad := fun ε hε hεM ↦ by
    have h1 := h_eps_bound ε hε hεM
    have hval_int_oc : IntegrableOn (fun r : ℝ ↦ r ^ (γ - 1) * (u (r • θ.1)) ^ 2) (Ioc 0 M) :=
      hval_int_M.congr_set_ae Ioo_ae_eq_Ioc.symm
    have hrad_int_oc : IntegrableOn (fun r : ℝ ↦ r ^ (γ + 1) * ⟪gradient u (r • θ.1), θ.1⟫ ^ 2)
        (Ioc 0 M) :=
      hrad_int_M.congr_set_ae Ioo_ae_eq_Ioc.symm
    have hI_val_oc : I_val = ∫ r in Ioc 0 M, r ^ (γ - 1) * (u (r • θ.1)) ^ 2 :=
      setIntegral_congr_set Ioo_ae_eq_Ioc
    have hI_rad_oc : I_rad = ∫ r in Ioc 0 M, r ^ (γ + 1) * ⟪gradient u (r • θ.1), θ.1⟫ ^ 2 :=
      setIntegral_congr_set Ioo_ae_eq_Ioc
    have hsub_oc : Ioc ε M ⊆ Ioc 0 M := fun r hr ↦ ⟨hε.trans hr.1, hr.2⟩
    let f₁ : ℝ → ℝ := fun r ↦ r ^ ((γ - 1) / 2) * |u (r • θ.1)|
    let f₂ : ℝ → ℝ := fun r ↦ r ^ ((γ + 1) / 2) * |⟪gradient u (r • θ.1), θ.1⟫|
    have hf₁_mem : MemLp f₁ (ENNReal.ofReal 2) (volume.restrict (Ioc 0 M)) := by
      have hm : AEStronglyMeasurable f₁ (volume.restrict (Ioc 0 M)) :=
        ((measurable_id.pow_const _).mul
          ((hu_c1.continuous.comp
            (continuous_id.smul continuous_const)).abs.measurable)).aestronglyMeasurable
      rw [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq hm]
      refine hval_int_oc.congr (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ ?_)
      dsimp only [f₁]
      rw [mul_pow, ← Real.rpow_natCast (r ^ ((γ - 1) / 2)) 2, ← Real.rpow_mul hr.1.le, sq_abs]
      congr 2; push_cast; ring
    have hf₂_mem : MemLp f₂ (ENNReal.ofReal 2) (volume.restrict (Ioc 0 M)) := by
      have hm : AEStronglyMeasurable f₂ (volume.restrict (Ioc 0 M)) :=
        ((measurable_id.pow_const _).mul
          (((hgrad_cont.comp (continuous_id.smul continuous_const)).inner
            continuous_const).abs.measurable)).aestronglyMeasurable
      rw [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq hm]
      refine hrad_int_oc.congr (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ ?_)
      dsimp only [f₂]
      rw [mul_pow, ← Real.rpow_natCast (r ^ ((γ + 1) / 2)) 2, ← Real.rpow_mul hr.1.le, sq_abs]
      congr 2; push_cast; ring
    have : ENNReal.HolderTriple (ENNReal.ofReal 2) (ENNReal.ofReal 2) 1 := by
      rw [ENNReal.ofReal_ofNat]; exact ⟨by simp [ENNReal.inv_two_add_inv_two]⟩
    have hhold := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      hf₁_mem hf₂_mem
    have hlhs : ∫ r in Ioc ε M, f₁ r * f₂ r ≤ ∫ r in Ioc 0 M, ‖f₁ r‖ * ‖f₂ r‖ := by
      have hint12 : IntegrableOn (fun r ↦ ‖f₁ r‖ * ‖f₂ r‖) (Ioc 0 M) :=
        hf₁_mem.norm.integrable_mul hf₂_mem.norm
      have heq_nn : ∫ r in Ioc ε M, f₁ r * f₂ r = ∫ r in Ioc ε M, ‖f₁ r‖ * ‖f₂ r‖ :=
        setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
          dsimp only [f₁, f₂]
          rw [Real.norm_of_nonneg
              (mul_nonneg (Real.rpow_nonneg (hε.trans hr.1).le _) (abs_nonneg _)),
            Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hε.trans hr.1).le _) (abs_nonneg _))]
      rw [heq_nn]
      exact setIntegral_mono_set hint12
        (ae_of_all _ fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
        hsub_oc.eventuallySubset
    have hr1 : (∫ r in Ioc 0 M, ‖f₁ r‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = Real.sqrt I_val := by
      rw [← Real.sqrt_eq_rpow, hI_val_oc]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      dsimp only [f₁]
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr.1.le _) (abs_nonneg _)),
        Real.rpow_two, mul_pow, ← Real.rpow_natCast (r ^ ((γ - 1) / 2)) 2,
        ← Real.rpow_mul hr.1.le, sq_abs]
      congr 2; push_cast; ring
    have hr2 : (∫ r in Ioc 0 M, ‖f₂ r‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = Real.sqrt I_rad := by
      rw [← Real.sqrt_eq_rpow, hI_rad_oc]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      dsimp only [f₂]
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr.1.le _) (abs_nonneg _)),
        Real.rpow_two, mul_pow, ← Real.rpow_natCast (r ^ ((γ + 1) / 2)) 2,
        ← Real.rpow_mul hr.1.le, sq_abs]
      congr 2; push_cast; ring
    rw [hr1, hr2] at hhold
    exact h1.trans (mul_le_mul_of_nonneg_left (hlhs.trans hhold) zero_le_two) |>.trans_eq (by ring)
  -- Pass `ε → 0⁺` via dominated convergence on `Ioc 0 M`.
  have hI_val_lim : Tendsto (fun k : ℕ ↦
      ∫ r in Ioc (M / ((k : ℝ) + 2)) M, r ^ (γ - 1) * (u (r • θ.1)) ^ 2) atTop (𝓝 I_val) := by
    have hval_int_oc : IntegrableOn (fun r : ℝ ↦ r ^ (γ - 1) * (u (r • θ.1)) ^ 2) (Ioc 0 M) :=
      hval_int_M.congr_set_ae Ioo_ae_eq_Ioc.symm
    have hI_val_oc : I_val = ∫ r in Ioc 0 M, r ^ (γ - 1) * (u (r • θ.1)) ^ 2 :=
      setIntegral_congr_set Ioo_ae_eq_Ioc
    rw [hI_val_oc]
    let F_k : ℕ → ℝ → ℝ := fun k r ↦
      (Ioc (M / ((k : ℝ) + 2)) M).indicator (fun r ↦ r ^ (γ - 1) * (u (r • θ.1)) ^ 2) r
    have hF_meas (k : ℕ) : AEStronglyMeasurable (F_k k) (volume.restrict (Ioc 0 M)) :=
      (hval_int_oc.aestronglyMeasurable.indicator measurableSet_Ioc)
    have hF_dom : ∀ k : ℕ, ∀ᵐ r ∂(volume.restrict (Ioc 0 M)),
        ‖F_k k r‖ ≤ r ^ (γ - 1) * (u (r • θ.1)) ^ 2 := fun k ↦
      ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ by
        dsimp [F_k]; by_cases hm : r ∈ Ioc (M / ((k : ℝ) + 2)) M
        · rw [indicator_of_mem hm]
          exact (abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hr.1.le _) (sq_nonneg _))).le
        · rw [indicator_of_notMem hm]
          simpa using mul_nonneg (Real.rpow_nonneg hr.1.le _) (sq_nonneg _)
    have hF_lim : ∀ᵐ r ∂(volume.restrict (Ioc 0 M)),
        Tendsto (fun k ↦ F_k k r) atTop (𝓝 (r ^ (γ - 1) * (u (r • θ.1)) ^ 2)) :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ by
        have hlim0 : Tendsto (fun k : ℕ ↦ M / ((k : ℝ) + 2)) atTop (𝓝 0) := by
          have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
          simpa [Function.comp_def, div_eq_mul_inv, Nat.cast_add, Nat.cast_one, add_assoc,
            one_add_one_eq_two] using this.const_mul M
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hlim0.eventually (gt_mem_nhds hr.1)] with k hk
        dsimp [F_k]; rw [indicator_of_mem (Set.mem_Ioc.mpr ⟨hk, hr.2⟩)]
    have htend := tendsto_integral_of_dominated_convergence
      (fun r ↦ r ^ (γ - 1) * (u (r • θ.1)) ^ 2) hF_meas hval_int_oc hF_dom hF_lim
    refine htend.congr fun k ↦ ?_
    have hsub : Ioc (M / ((k : ℝ) + 2)) M ⊆ Ioc 0 M := fun r hr ↦
      ⟨lt_trans (by positivity) hr.1, hr.2⟩
    have hind_eq : ∫ a in Ioc (0 : ℝ) M, F_k k a =
        ∫ a in Ioc (0 : ℝ) M, (Ioc (M / ((k : ℝ) + 2)) M).indicator
          (fun r ↦ r ^ (γ - 1) * (u (r • θ.1)) ^ 2) a := rfl
    rw [hind_eq, setIntegral_indicator measurableSet_Ioc, inter_comm, inter_eq_left.mpr hsub]
  have hI_val_cs : γ * I_val ≤ 2 * Real.sqrt I_val * Real.sqrt I_rad :=
    le_of_tendsto (hI_val_lim.const_mul γ) (Eventually.of_forall fun k ↦
      h_cs_eps (M / ((k : ℝ) + 2)) (by positivity) (div_lt_self hM_pos (by linarith)))
  have hI_val_le : I_val ≤ (2 / γ) ^ 2 * I_rad := by
    rcases eq_or_lt_of_le hI_val_nn with h0 | hpos
    · rw [← h0]; positivity
    · have hsq_le : γ * Real.sqrt I_val ≤ 2 * Real.sqrt I_rad := by
        have h1 : γ * Real.sqrt I_val * Real.sqrt I_val = γ * I_val := by
          rw [mul_assoc, Real.mul_self_sqrt hI_val_nn]
        have h2 : γ * Real.sqrt I_val * Real.sqrt I_val ≤
            2 * Real.sqrt I_rad * Real.sqrt I_val := by
          linarith
        exact le_of_mul_le_mul_right h2 (Real.sqrt_pos.mpr hpos)
      have hdiv : Real.sqrt I_val ≤ (2 / γ) * Real.sqrt I_rad := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hγ]; linarith
      have hsq2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hdiv 2
      rwa [Real.sq_sqrt hI_val_nn, mul_pow, Real.sq_sqrt hI_rad_nn] at hsq2
  rw [hI_val_eq, ← hI_grad_ofReal, ENNReal.rpow_two, ← ENNReal.ofReal_pow (div_pos two_pos hγ).le 2,
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (hI_val_le.trans (mul_le_mul_of_nonneg_left hrad_le_Igrad
    (sq_nonneg _)))

end RadialHardyWeights

end TauCeti
