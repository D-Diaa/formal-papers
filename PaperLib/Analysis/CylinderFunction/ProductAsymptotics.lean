module

public import PaperLib.Analysis.CylinderFunction.HankelBridge
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import TauCeti.Analysis.SpecialFunctions.BesselI

import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.Wronskian
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Turan

/-!
# Large-Order Product and Calderón Cross-Product Asymptotics for Cylinder Functions

Building on `PaperLib.Analysis.CylinderFunction.HankelBridge`, this module proves sharp
large-order Wronskian product asymptotics, derivative-product expansions, and Calderón cross-product
limits for both oscillatory cylinder functions `(J_n, H_n^{(2)})` and modified Bessel functions
`(I_n, K_n)`:

1. **Oscillatory Wronskian product and Calderón cross-product asymptotics** (`0 < x`):
   `π m J_m(x) Y_m(x) + 1 = O(1 / m^2)`, cofinite asymptotic expansions for
   `-(π x / 2) J_n(x) H_n^{(2)}(x)` and `-(π x / 2) J_n'(x) (H_n^{(2)})'(x)`, and the Calderón
   cross-product asymptotic `1 / 4 + O((1 + |n|)^(-1))`.
2. **Modified Bessel strict signs and large-order product asymptotics** (`0 < y`, `n : ℤ`):
   unconditional strict signs `0 < I_n(y)`, `0 < K_n(y)`, `0 < I_n'(y)`, `K_n'(y) < 0`, together
   with `2 m I_m(y) K_m(y) - 1 = O(1 / m^2)` and cofinite expansions for `-y I_n(y) K_n(y)`,
   `y I_n'(y) K_n'(y)`, and their Calderón cross-product `1 / 4 + O((1 + |n|)^(-1))`.

## Main declarations

* `Real.isBigO_pi_mul_besselJ_mul_besselYInt_add_one`, `Complex.isBigO_besselJ_mul_hankelH2Int_sub`,
  `Complex.tendsto_abs_mul_besselJ_mul_hankelH2Int`,
  `Complex.isBigO_deriv_besselJ_mul_deriv_hankelH2Int_sub`,
  `Complex.tendsto_deriv_besselJ_mul_deriv_hankelH2Int_div_abs`,
  `Complex.isBigO_calderon_hankelH2Int_sub_quarter`, `Complex.tendsto_calderon_hankelH2Int`.
* `Real.besselI_intCast_pos`, `Real.besselK_intCast_pos`, `Real.deriv_besselI_intCast_pos`,
  `Real.deriv_besselK_neg`, `Real.deriv_besselK_intCast_neg`,
  `Real.isBigO_two_mul_besselI_mul_besselK_sub_one`, `Real.isBigO_besselI_mul_besselK_sub`,
  `Real.tendsto_abs_mul_besselI_mul_besselK`, `Real.isBigO_deriv_besselI_mul_deriv_besselK_sub`,
  `Real.tendsto_deriv_besselI_mul_deriv_besselK_div_abs`,
  `Real.isBigO_calderon_besselI_besselK_sub_quarter`, `Real.tendsto_calderon_besselI_besselK`.
-/

public section

noncomputable section

open Filter Set Asymptotics
open scoped Nat Topology Real ContDiff

/-! ### Cofinite transfer, asymptotic algebra, and integer-order parity helpers -/

private lemma tendsto_natAbs_cofinite : Tendsto Int.natAbs cofinite atTop := by
  rw [tendsto_atTop]
  intro N
  rw [eventually_cofinite]
  refine (Set.finite_Icc (-(N : ℤ)) (N : ℤ)).subset fun n hn ↦ ?_
  rw [Set.mem_ofPred_eq, not_le] at hn
  exact ⟨by omega, by omega⟩

private lemma eventually_ne_zero_cofinite : ∀ᶠ n : ℤ in cofinite, n ≠ 0 := by
  rw [eventually_cofinite]; simp

private lemma abs_intCast_real (n : ℤ) : |(n : ℝ)| = (n.natAbs : ℝ) := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private lemma ofReal_isBigO {α : Type*} {l : Filter α} {f g : α → ℝ}
    (h : f =O[l] g) : (fun x ↦ (f x : ℂ)) =O[l] g := by
  rw [isBigO_iff] at h ⊢
  simpa only [Complex.norm_real] using h

private lemma sq_le_two_mul_factorial {m : ℕ} (hm : 2 ≤ m) :
    (m : ℝ) ^ 2 ≤ 2 * (m.factorial : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hk : 1 ≤ k.factorial := Nat.factorial_pos k
  have h1 : (2 + k) * (1 + k) ≤ (2 + k).factorial := by
    rw [show 2 + k = (k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  exact_mod_cast (by nlinarith : (2 + k) ^ 2 ≤ 2 * ((2 + k) * (1 + k))).trans
    (Nat.mul_le_mul_left 2 h1)

private lemma factorial_succ_sub_one_real {m : ℕ} (hm : 1 ≤ m) :
    (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
  conv_lhs => rw [← Nat.sub_add_cancel hm, Nat.factorial_succ]
  push_cast [hm]; ring

private lemma isBigO_inv_sub_nat :
    (fun m : ℕ ↦ ((m - 1 : ℕ) : ℝ)⁻¹) =O[atTop] (fun m : ℕ ↦ (m : ℝ)⁻¹) := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with m hm
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - 1)
  rw [norm_inv, norm_inv, Real.norm_natCast, Real.norm_natCast, ← one_div, ← one_div,
    mul_one_div, div_le_div_iff₀ hm1_pos hm_pos]
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; linarith

private lemma isBigO_inv_pred_factorial :
    (fun m : ℕ ↦ (((m - 1).factorial : ℝ))⁻¹) =O[atTop] (fun m : ℕ ↦ (m : ℝ)⁻¹) := by
  refine (IsBigO.of_bound 1 ?_).trans isBigO_inv_sub_nat
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with m hm
  rw [norm_inv, norm_inv, Real.norm_natCast, Real.norm_natCast, one_mul]
  exact inv_anti₀ (by exact_mod_cast (by omega : 1 ≤ m - 1))
    (Nat.cast_le.mpr (Nat.self_le_factorial (m - 1)))

private lemma isBigO_inv_nat_rpow_neg_one :
    (fun m : ℕ ↦ (m : ℝ)⁻¹) =O[atTop] (fun m : ℕ ↦ (1 + (m : ℝ)) ^ (-1 : ℝ)) := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1m : 0 < 1 + (m : ℝ) := by positivity
  rw [Real.rpow_neg_one, norm_inv, norm_inv, Real.norm_natCast, Real.norm_of_nonneg h1m.le,
    ← one_div, ← one_div, mul_one_div, div_le_div_iff₀ (by positivity) h1m]
  linarith

private lemma isBigO_inv_sq_nat_rpow_neg_two :
    (fun m : ℕ ↦ 1 / (m : ℝ) ^ 2) =O[atTop] (fun m : ℕ ↦ (1 + (m : ℝ)) ^ (-2 : ℝ)) := by
  refine IsBigO.of_bound 4 ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1m : 0 < 1 + (m : ℝ) := by positivity
  have hrpow : (1 + (m : ℝ)) ^ (-2 : ℝ) = 1 / (1 + (m : ℝ)) ^ 2 := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1m.le, Real.rpow_natCast,
      one_div]
  rw [hrpow, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma isBigO_inv_sub_inv_one_add_nat :
    (fun m : ℕ ↦ 1 / (m : ℝ) - 1 / (1 + (m : ℝ))) =O[atTop]
      (fun m : ℕ ↦ (1 + (m : ℝ)) ^ (-2 : ℝ)) := by
  refine (IsBigO.of_bound 1 ?_).trans isBigO_inv_sq_nat_rpow_neg_two
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have h1m : 0 < 1 + (m : ℝ) := by positivity
  have hsub : 1 / (m : ℝ) - 1 / (1 + (m : ℝ)) = 1 / ((m : ℝ) * (1 + (m : ℝ))) := by
    field_simp [hm_pos.ne', h1m.ne']; ring
  rw [hsub, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

private lemma isBigO_inv_sq_sub_nat :
    (fun m : ℕ ↦ 1 / ((m - 1 : ℕ) : ℝ) ^ 2) =O[atTop] (fun m : ℕ ↦ 1 / (m : ℝ) ^ 2) := by
  simpa [one_div, sq] using isBigO_inv_sub_nat.mul isBigO_inv_sub_nat

private lemma isBigO_inv_nat_le_one :
    (fun m : ℕ ↦ (m : ℝ)⁻¹) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  rw [norm_inv, Real.norm_natCast, norm_one, one_mul]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast hm)

private lemma tendsto_one_add_abs_rpow_neg_cofinite {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n : ℤ ↦ (1 + |(n : ℝ)|) ^ (-p)) cofinite (𝓝 0) := by
  have ht2 : Tendsto (fun m : ℕ ↦ (1 + (m : ℝ)) ^ (-p)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hp).comp
      (tendsto_atTop_add_const_left atTop 1 tendsto_natCast_atTop_atTop)
  exact (ht2.comp tendsto_natAbs_cofinite).congr fun n ↦ by
    dsimp only [Function.comp_apply]; rw [abs_intCast_real]

private lemma tendsto_abs_mul_of_isBigO {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {P : ℤ → 𝕜} {a : 𝕜}
    (hP : (fun n : ℤ ↦ P n - a / (2 * algebraMap ℝ 𝕜 (1 + |(n : ℝ)|))) =O[cofinite]
      (fun n : ℤ ↦ (1 + |(n : ℝ)|) ^ (-2 : ℝ))) :
    Tendsto (fun n : ℤ ↦ algebraMap ℝ 𝕜 |(n : ℝ)| * P n) cofinite (𝓝 (a / 2)) := by
  have habs_o : (fun n : ℤ ↦ algebraMap ℝ 𝕜 |(n : ℝ)|) =O[cofinite]
      (fun n : ℤ ↦ 1 + |(n : ℝ)|) :=
    IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ by
      rw [norm_algebraMap', Real.norm_of_nonneg (abs_nonneg _),
        Real.norm_of_nonneg (by positivity), one_mul]
      linarith [abs_nonneg (n : ℝ)])
  have hterm1 : (fun n : ℤ ↦
        algebraMap ℝ 𝕜 |(n : ℝ)| * (P n - a / (2 * algebraMap ℝ 𝕜 (1 + |(n : ℝ)|))))
      =O[cofinite] (fun n : ℤ ↦ (1 + |(n : ℝ)|) ^ (-1 : ℝ)) := by
    refine (habs_o.mul hP).congr_right fun n ↦ ?_
    nth_rw 1 [← Real.rpow_one (1 + |(n : ℝ)|)]
    rw [← Real.rpow_add (by positivity : 0 < 1 + |(n : ℝ)|)]; norm_num
  have hterm2 : (fun n : ℤ ↦ -a / (2 * algebraMap ℝ 𝕜 (1 + |(n : ℝ)|))) =O[cofinite]
      (fun n : ℤ ↦ (1 + |(n : ℝ)|) ^ (-1 : ℝ)) := by
    refine IsBigO.of_bound (‖a‖ / 2) (Eventually.of_forall fun n ↦ ?_)
    have hpos : 0 < 1 + |(n : ℝ)| := by positivity
    have h2n : ‖(2 : 𝕜)‖ = 2 := by
      rw [show (2 : 𝕜) = algebraMap ℝ 𝕜 2 from (map_ofNat (algebraMap ℝ 𝕜) 2).symm,
        norm_algebraMap', Real.norm_ofNat]
    rw [Real.rpow_neg_one, Real.norm_of_nonneg (inv_pos.mpr hpos).le, norm_div, norm_neg,
      norm_mul, h2n, norm_algebraMap', Real.norm_of_nonneg hpos.le,
      div_eq_mul_inv, mul_inv, div_eq_mul_inv]
    ring_nf
    exact le_rfl
  have hdiff : (fun n : ℤ ↦ algebraMap ℝ 𝕜 |(n : ℝ)| * P n - a / 2) =O[cofinite]
      (fun n : ℤ ↦ (1 + |(n : ℝ)|) ^ (-1 : ℝ)) := by
    refine (hterm1.add hterm2).congr_left fun n ↦ ?_
    have h1m : algebraMap ℝ 𝕜 (1 + |(n : ℝ)|) ≠ 0 := by
      rw [← map_zero (algebraMap ℝ 𝕜)]
      exact (RingHom.injective (algebraMap ℝ 𝕜)).ne (by positivity : 1 + |(n : ℝ)| ≠ 0)
    have h2 : (2 : 𝕜) ≠ 0 := by
      rw [show (2 : 𝕜) = algebraMap ℝ 𝕜 2 from (map_ofNat (algebraMap ℝ 𝕜) 2).symm,
        ← map_zero (algebraMap ℝ 𝕜)]
      exact (RingHom.injective (algebraMap ℝ 𝕜)).ne two_ne_zero
    have hadd : algebraMap ℝ 𝕜 (1 + |(n : ℝ)|) = 1 + algebraMap ℝ 𝕜 |(n : ℝ)| := by
      simp only [map_add, map_one]
    calc algebraMap ℝ 𝕜 |(n : ℝ)| * (P n - a / (2 * algebraMap ℝ 𝕜 (1 + |(n : ℝ)|))) +
          -a / (2 * algebraMap ℝ 𝕜 (1 + |(n : ℝ)|))
        = algebraMap ℝ 𝕜 |(n : ℝ)| * P n -
            a * (1 + algebraMap ℝ 𝕜 |(n : ℝ)|) / (2 * algebraMap ℝ 𝕜 (1 + |(n : ℝ)|)) := by
          field_simp [h1m, h2]; ring
      _ = algebraMap ℝ 𝕜 |(n : ℝ)| * P n - a / 2 := by
          rw [← hadd, mul_div_mul_right a 2 h1m]
  have h0 := hdiff.trans_tendsto (tendsto_one_add_abs_rpow_neg_cofinite zero_lt_one)
  simpa using h0.add (tendsto_const_nhds (x := a / 2))

private lemma tendsto_div_abs_of_isBigO {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {Q : ℤ → 𝕜} {b : 𝕜}
    (hQ : (fun n : ℤ ↦ Q n - b * algebraMap ℝ 𝕜 |(n : ℝ)|) =O[cofinite]
      (fun n : ℤ ↦ (1 + |(n : ℝ)|) ^ (-1 : ℝ))) :
    Tendsto (fun n : ℤ ↦ Q n / algebraMap ℝ 𝕜 |(n : ℝ)|) cofinite (𝓝 b) := by
  have hinv : (fun n : ℤ ↦ (algebraMap ℝ 𝕜 |(n : ℝ)|)⁻¹) =O[cofinite]
      (fun _ : ℤ ↦ (1 : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ne_zero_cofinite] with n hn
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [abs_intCast_real]; exact_mod_cast Int.natAbs_pos.mpr hn
    rw [norm_inv, norm_algebraMap', Real.norm_of_nonneg (abs_nonneg _), norm_one, one_mul]
    exact inv_le_one_of_one_le₀ h1
  have hdiff : (fun n : ℤ ↦ Q n / algebraMap ℝ 𝕜 |(n : ℝ)| - b) =O[cofinite]
      (fun n : ℤ ↦ (1 + |(n : ℝ)|) ^ (-1 : ℝ)) := by
    refine (hQ.mul hinv).congr' ?_ (Eventually.of_forall fun _ ↦ mul_one _)
    filter_upwards [eventually_ne_zero_cofinite] with n hn
    have hn0 : algebraMap ℝ 𝕜 |(n : ℝ)| ≠ 0 := by
      rw [← map_zero (algebraMap ℝ 𝕜)]
      exact (RingHom.injective (algebraMap ℝ 𝕜)).ne (abs_ne_zero.mpr (Int.cast_ne_zero.mpr hn))
    field_simp [hn0]
  have h0 := hdiff.trans_tendsto (tendsto_one_add_abs_rpow_neg_cofinite zero_lt_one)
  simpa using h0.add (tendsto_const_nhds (x := b))

private lemma isBigO_calderon_cross_product {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {P Q : ℤ → 𝕜} {a b : 𝕜} (hab : a * b = 1)
    (hP : (fun n : ℤ ↦ P n - a / (2 * algebraMap ℝ 𝕜 (1 + |(n : ℝ)|))) =O[cofinite]
      (fun n : ℤ ↦ (1 + |(n : ℝ)|) ^ (-2 : ℝ)))
    (hQ : (fun n : ℤ ↦ Q n - b * algebraMap ℝ 𝕜 |(n : ℝ)| / 2) =O[cofinite]
      (fun n : ℤ ↦ (1 + |(n : ℝ)|) ^ (-1 : ℝ))) :
    (fun n : ℤ ↦ P n * Q n - (1 / 4 : 𝕜)) =O[cofinite]
      (fun n : ℤ ↦ (1 + |(n : ℝ)|) ^ (-1 : ℝ)) := by
  set R : ℤ → 𝕜 := fun n ↦ P n - a / (2 * algebraMap ℝ 𝕜 (1 + |(n : ℝ)|))
  set S : ℤ → 𝕜 := fun n ↦ Q n - b * algebraMap ℝ 𝕜 |(n : ℝ)| / 2
  have h2n : ‖(2 : 𝕜)‖ = 2 := by
    rw [show (2 : 𝕜) = algebraMap ℝ 𝕜 2 from (map_ofNat (algebraMap ℝ 𝕜) 2).symm,
      norm_algebraMap', Real.norm_ofNat]
  have h4n : ‖(4 : 𝕜)‖ = 4 := by
    rw [show (4 : 𝕜) = algebraMap ℝ 𝕜 4 from (map_ofNat (algebraMap ℝ 𝕜) 4).symm,
      norm_algebraMap', Real.norm_ofNat]
  have hinv_le : (fun n : ℤ ↦ (1 + |(n : ℝ)|) ^ (-1 : ℝ)) =O[cofinite]
      (fun _ : ℤ ↦ (1 : ℝ)) :=
    IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ by
      have h1 : 1 ≤ 1 + |(n : ℝ)| := by linarith [abs_nonneg (n : ℝ)]
      rw [Real.rpow_neg_one, Real.norm_of_nonneg (by positivity), norm_one, one_mul]
      exact inv_le_one_of_one_le₀ h1)
  have hR1 : R =O[cofinite] (fun _ : ℤ ↦ (1 : ℝ)) := by
    refine hP.trans (IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_))
    have h1 : 1 ≤ 1 + |(n : ℝ)| := by linarith [abs_nonneg (n : ℝ)]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), norm_one, one_mul]
    exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
  have ht1 : (fun n : ℤ ↦ R n * S n) =O[cofinite]
      (fun n : ℤ ↦ (1 + |(n : ℝ)|) ^ (-1 : ℝ)) :=
    (hR1.mul hQ).congr_right fun _ ↦ one_mul _
  have ht2 : (fun n : ℤ ↦ R n * (b * algebraMap ℝ 𝕜 |(n : ℝ)| / 2)) =O[cofinite]
      (fun n : ℤ ↦ (1 + |(n : ℝ)|) ^ (-1 : ℝ)) := by
    have hQ0 : (fun n : ℤ ↦ b * algebraMap ℝ 𝕜 |(n : ℝ)| / 2) =O[cofinite]
        (fun n : ℤ ↦ (1 + |(n : ℝ)|) ^ (1 : ℝ)) := by
      refine IsBigO.of_bound (‖b‖ / 2) (Eventually.of_forall fun n ↦ ?_)
      rw [Real.rpow_one, Real.norm_of_nonneg (by positivity), norm_div, norm_mul, h2n,
        norm_algebraMap', Real.norm_of_nonneg (abs_nonneg _)]
      have hle : |(n : ℝ)| ≤ 1 + |(n : ℝ)| := by linarith
      calc ‖b‖ * |(n : ℝ)| / 2 ≤ ‖b‖ * (1 + |(n : ℝ)|) / 2 := by gcongr
        _ = ‖b‖ / 2 * (1 + |(n : ℝ)|) := by ring
    refine (hP.mul hQ0).congr_right fun n ↦ ?_
    rw [← Real.rpow_add (by positivity : 0 < 1 + |(n : ℝ)|)]; norm_num
  have ht3 : (fun n : ℤ ↦ (a / (2 * algebraMap ℝ 𝕜 (1 + |(n : ℝ)|))) * S n) =O[cofinite]
      (fun n : ℤ ↦ (1 + |(n : ℝ)|) ^ (-1 : ℝ)) := by
    have hP0 : (fun n : ℤ ↦ a / (2 * algebraMap ℝ 𝕜 (1 + |(n : ℝ)|))) =O[cofinite]
        (fun _ : ℤ ↦ (1 : ℝ)) := by
      refine (IsBigO.of_bound (‖a‖ / 2) (Eventually.of_forall fun n ↦ ?_)).trans hinv_le
      have hpos : 0 < 1 + |(n : ℝ)| := by positivity
      rw [Real.rpow_neg_one, Real.norm_of_nonneg (inv_pos.mpr hpos).le, norm_div, norm_mul, h2n,
        norm_algebraMap', Real.norm_of_nonneg hpos.le, div_eq_mul_inv, mul_inv]
      ring_nf
      exact le_rfl
    exact (hP0.mul hQ).congr_right fun _ ↦ one_mul _
  have ht4 : (fun n : ℤ ↦ (-1 : 𝕜) / (4 * algebraMap ℝ 𝕜 (1 + |(n : ℝ)|))) =O[cofinite]
      (fun n : ℤ ↦ (1 + |(n : ℝ)|) ^ (-1 : ℝ)) := by
    refine IsBigO.of_bound (1 / 4) (Eventually.of_forall fun n ↦ ?_)
    have hpos : 0 < 1 + |(n : ℝ)| := by positivity
    rw [Real.rpow_neg_one, Real.norm_of_nonneg (inv_pos.mpr hpos).le, norm_div, norm_neg,
      norm_one, norm_mul, h4n, norm_algebraMap', Real.norm_of_nonneg hpos.le,
      one_div, mul_inv]
    ring_nf
    exact le_rfl
  refine (((ht1.add ht2).add ht3).add ht4).congr_left fun n ↦ ?_
  dsimp only [R, S]
  have h1m : algebraMap ℝ 𝕜 (1 + |(n : ℝ)|) ≠ 0 := by
    rw [← map_zero (algebraMap ℝ 𝕜)]
    exact (RingHom.injective (algebraMap ℝ 𝕜)).ne (by positivity : 1 + |(n : ℝ)| ≠ 0)
  have h4 : (4 : 𝕜) ≠ 0 := by
    rw [show (4 : 𝕜) = algebraMap ℝ 𝕜 4 from (map_ofNat (algebraMap ℝ 𝕜) 4).symm,
      ← map_zero (algebraMap ℝ 𝕜)]
    exact (RingHom.injective (algebraMap ℝ 𝕜)).ne (by norm_num : (4 : ℝ) ≠ 0)
  have hadd : algebraMap ℝ 𝕜 (1 + |(n : ℝ)|) = 1 + algebraMap ℝ 𝕜 |(n : ℝ)| := by
    simp only [map_add, map_one]
  calc (P n - a / (2 * algebraMap ℝ 𝕜 (1 + |(n : ℝ)|))) *
          (Q n - b * algebraMap ℝ 𝕜 |(n : ℝ)| / 2) +
        (P n - a / (2 * algebraMap ℝ 𝕜 (1 + |(n : ℝ)|))) * (b * algebraMap ℝ 𝕜 |(n : ℝ)| / 2) +
        a / (2 * algebraMap ℝ 𝕜 (1 + |(n : ℝ)|)) * (Q n - b * algebraMap ℝ 𝕜 |(n : ℝ)| / 2) +
        (-1 : 𝕜) / (4 * algebraMap ℝ 𝕜 (1 + |(n : ℝ)|))
      = P n * Q n -
          (a * b * algebraMap ℝ 𝕜 |(n : ℝ)| + 1) / (4 * algebraMap ℝ 𝕜 (1 + |(n : ℝ)|)) := by
        have h2 : (2 : 𝕜) ≠ 0 := by
          rw [show (2 : 𝕜) = algebraMap ℝ 𝕜 2 from (map_ofNat (algebraMap ℝ 𝕜) 2).symm,
            ← map_zero (algebraMap ℝ 𝕜)]
          exact (RingHom.injective (algebraMap ℝ 𝕜)).ne two_ne_zero
        field_simp [h1m, h2, h4]; ring
    _ = P n * Q n - 1 / 4 := by
        rw [hab, one_mul, add_comm (algebraMap ℝ 𝕜 |(n : ℝ)|) 1, ← hadd,
          show (algebraMap ℝ 𝕜 (1 + |(n : ℝ)|)) / (4 * algebraMap ℝ 𝕜 (1 + |(n : ℝ)|)) = 1 / 4 by
            field_simp [h1m, h4]]

private def intParitySign (n : ℤ) : ℝ := if 0 ≤ n then 1 else (-1 : ℝ) ^ n.natAbs

private lemma intParitySign_sq (n : ℤ) : intParitySign n * intParitySign n = 1 := by
  dsimp only [intParitySign]
  split_ifs
  · ring
  · rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

private lemma besselJ_eq_intParitySign_mul_natAbs (n : ℤ) (x : ℝ) :
    Real.besselJ (n : ℝ) x = intParitySign n * Real.besselJ (n.natAbs : ℝ) x := by
  dsimp only [intParitySign]
  split_ifs with hn
  · conv_lhs => rw [show n = (n.natAbs : ℤ) from (Int.natAbs_of_nonneg hn).symm, Int.cast_natCast]
    ring
  · conv_lhs => rw [show n = -(n.natAbs : ℤ) by omega]
    rw [Real.besselJ_neg_int (n.natAbs : ℤ) x, zpow_natCast, Int.cast_natCast]

private lemma deriv_besselJ_eq_intParitySign_mul_natAbs (n : ℤ) (x : ℝ) :
    deriv (Real.besselJ (n : ℝ)) x = intParitySign n * deriv (Real.besselJ (n.natAbs : ℝ)) x := by
  have hdiff : DifferentiableAt ℝ (Real.besselJ (n.natAbs : ℝ)) x := by
    have hc := (Real.contDiff_besselJ_int (n.natAbs : ℤ)).contDiffAt (x := x)
    rw [Int.cast_natCast] at hc
    exact hc.differentiableAt (by norm_num)
  rw [show Real.besselJ (n : ℝ) = fun y ↦ intParitySign n * Real.besselJ (n.natAbs : ℝ) y from
    funext (besselJ_eq_intParitySign_mul_natAbs n), deriv_const_mul _ hdiff]

private lemma hankelH2Int_eq_intParitySign_mul_natAbs (n : ℤ) (x : ℝ) :
    Complex.hankelH2Int n x = (intParitySign n : ℂ) * Complex.hankelH2Int n.natAbs x := by
  dsimp only [intParitySign]
  split_ifs with hn
  · conv_lhs => rw [show n = (n.natAbs : ℤ) from (Int.natAbs_of_nonneg hn).symm]
    simp
  · conv_lhs => rw [show n = -(n.natAbs : ℤ) by omega]
    rw [Complex.hankelH2Int_neg_int (n.natAbs : ℤ) x, zpow_natCast]
    push_cast; rfl

private lemma deriv_hankelH2Int_eq_intParitySign_mul_natAbs (n : ℤ) {x : ℝ} (hx : 0 < x) :
    deriv (Complex.hankelH2Int n) x =
      (intParitySign n : ℂ) * deriv (Complex.hankelH2Int n.natAbs) x := by
  rw [show Complex.hankelH2Int n = fun y ↦ (intParitySign n : ℂ) * Complex.hankelH2Int n.natAbs y
    from funext (hankelH2Int_eq_intParitySign_mul_natAbs n),
    deriv_const_mul _ ((Complex.contDiffAt_hankelH2Int n.natAbs hx).differentiableAt
      (by norm_num))]

/-! ### Section 1: Oscillatory Wronskian product and Calderón cross-product asymptotics -/

namespace Real

private lemma abs_deriv_besselJ_natCast_le {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 1 ≤ m) :
    |deriv (besselJ (m : ℝ)) x| ≤
      (1 / 2 + (x / 2) ^ 2) * ((x / 2) ^ (m - 1) / ((m - 1).factorial : ℝ)) := by
  set L : ℝ := x / 2
  have hL : 0 < L := half_pos hx
  have hx2L : x = 2 * L := by dsimp [L]; ring
  have hb0 := abs_besselJ_int_le_pow_div_factorial (m : ℤ) hL.le
  have hb1 := abs_besselJ_int_le_pow_div_factorial ((m + 1 : ℕ) : ℤ) hL.le
  rw [Int.natAbs_natCast, Int.cast_natCast, ← hx2L] at hb0 hb1
  rw [deriv_besselJ (m : ℝ) hx, show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring]
  have h1 : |(m : ℝ) / x * besselJ (m : ℝ) x| ≤
      (1 / 2) * (L ^ (m - 1) / ((m - 1).factorial : ℝ)) := by
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hpow : L ^ m = L * L ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
    rw [abs_mul, abs_of_pos (div_pos hm0 hx)]
    calc (m : ℝ) / x * |besselJ (m : ℝ) x|
        ≤ (m : ℝ) / x * (L ^ m / (m.factorial : ℝ)) := by gcongr
      _ = (1 / 2) * (L ^ (m - 1) / ((m - 1).factorial : ℝ)) := by
          rw [hx2L, hpow, factorial_succ_sub_one_real hm]
          field_simp [hL.ne', hm0.ne', (by positivity : ((m - 1).factorial : ℝ) ≠ 0)]
  have h2 : |besselJ ((m + 1 : ℕ) : ℝ) x| ≤
      L ^ 2 * (L ^ (m - 1) / ((m - 1).factorial : ℝ)) := by
    have hpow : L ^ (m + 1) = L ^ 2 * L ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm]
      ring_nf
    have hfac : ((m - 1).factorial : ℝ) ≤ ((m + 1).factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (by omega))
    calc |besselJ ((m + 1 : ℕ) : ℝ) x| ≤ L ^ (m + 1) / ((m + 1).factorial : ℝ) := hb1
      _ ≤ L ^ (m + 1) / ((m - 1).factorial : ℝ) := by gcongr
      _ = L ^ 2 * (L ^ (m - 1) / ((m - 1).factorial : ℝ)) := by rw [hpow]; ring
  calc |(m : ℝ) / x * besselJ (m : ℝ) x - besselJ ((m + 1 : ℕ) : ℝ) x|
      ≤ |(m : ℝ) / x * besselJ (m : ℝ) x| + |besselJ ((m + 1 : ℕ) : ℝ) x| := abs_sub _ _
    _ ≤ (1 / 2) * (L ^ (m - 1) / ((m - 1).factorial : ℝ)) +
          L ^ 2 * (L ^ (m - 1) / ((m - 1).factorial : ℝ)) := add_le_add h1 h2
    _ = (1 / 2 + L ^ 2) * (L ^ (m - 1) / ((m - 1).factorial : ℝ)) := by ring

private lemma isBigO_besselJ_succ_mul_besselYInt {x : ℝ} (hx : 0 < x) :
    (fun m : ℕ ↦ besselJ ((m + 1 : ℕ) : ℝ) x * besselYInt m x) =O[atTop]
      (fun m : ℕ ↦ 1 / (m : ℝ) ^ 2) := by
  have hL : 0 < x / 2 := half_pos hx
  have ht := (tendsto_besselYInt_div_factorial_pow hx).abs
  rw [abs_one] at ht
  refine IsBigO.of_bound (2 * (x / 2) / Real.pi) ?_
  filter_upwards [ht.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
    eventually_ge_atTop (1 : ℕ)] with m hmY hm
  have hbJ := abs_besselJ_int_le_pow_div_factorial ((m + 1 : ℕ) : ℤ) hL.le
  rw [Int.natAbs_natCast, Int.cast_natCast, show 2 * (x / 2) = x by ring] at hbJ
  set D : ℝ := ((m - 1).factorial : ℝ) / Real.pi * (x / 2) ^ (-(m : ℤ))
  have hD_pos : 0 < D := mul_pos (by positivity) (zpow_pos hL _)
  rw [abs_div, show |(-(((m - 1).factorial : ℝ) / Real.pi) * (x / 2) ^ (-(m : ℤ)))| = D by
    rw [show -(((m - 1).factorial : ℝ) / Real.pi) * (x / 2) ^ (-(m : ℤ)) = -D by dsimp [D]; ring,
      abs_neg, abs_of_pos hD_pos]] at hmY
  have hY_le : |besselYInt (m : ℤ) x| ≤ 2 * D := ((div_lt_iff₀ hD_pos).mp hmY).le
  have hfac :
      ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m : ℝ) * ((m - 1).factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, factorial_succ_sub_one_real hm]; ring
  have hpow : (x / 2) ^ (m + 1) * (x / 2) ^ (-(m : ℤ)) = x / 2 := by
    rw [zpow_neg, zpow_natCast, pow_succ', mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero m hL.ne'), mul_one]
  have hm_sq : (m : ℝ) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) * (m : ℝ) := by
    push_cast; nlinarith [m.cast_nonneg (α := ℝ)]
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  rw [norm_eq_abs, abs_mul, Real.norm_of_nonneg (by positivity)]
  calc |besselJ ((m + 1 : ℕ) : ℝ) x| * |besselYInt (m : ℤ) x|
      ≤ ((x / 2) ^ (m + 1) / ((m + 1).factorial : ℝ)) * (2 * D) := by gcongr
    _ = 2 * (x / 2) / Real.pi * (1 / (((m + 1 : ℕ) : ℝ) * (m : ℝ))) := by
        dsimp only [D]
        rw [hfac, show ((x / 2) ^ (m + 1) / (((m + 1 : ℕ) : ℝ) * (m : ℝ) *
              ((m - 1).factorial : ℝ))) *
            (2 * (((m - 1).factorial : ℝ) / Real.pi * (x / 2) ^ (-(m : ℤ)))) =
          2 * ((x / 2) ^ (m + 1) * (x / 2) ^ (-(m : ℤ))) * ((m - 1).factorial : ℝ) /
            (Real.pi * (((m + 1 : ℕ) : ℝ) * (m : ℝ)) * ((m - 1).factorial : ℝ)) by ring,
          hpow]
        field_simp [Real.pi_ne_zero, hm_pos.ne', (by positivity : ((m - 1).factorial : ℝ) ≠ 0),
          (by positivity : ((m + 1 : ℕ) : ℝ) ≠ 0)]
    _ ≤ 2 * (x / 2) / Real.pi * (1 / (m : ℝ) ^ 2) := by gcongr

/-- **Large-order Wronskian product asymptotic** (`0 < x`):
`π m J_m(x) Y_m(x) + 1 = O(1 / m^2)` as `m → ∞`. -/
theorem isBigO_pi_mul_besselJ_mul_besselYInt_add_one {x : ℝ} (hx : 0 < x) :
    (fun m : ℕ ↦ Real.pi * (m : ℝ) * besselJ m x * besselYInt m x + 1) =O[atTop]
      (fun m : ℕ ↦ 1 / ((m : ℝ) ^ 2)) := by
  have h1 := isBigO_besselJ_succ_mul_besselYInt hx
  have h2 : (fun m : ℕ ↦ besselJ (m : ℝ) x * besselYInt ((m : ℤ) - 1) x) =O[atTop]
      (fun m : ℕ ↦ 1 / (m : ℝ) ^ 2) := by
    refine ((h1.comp_tendsto (tendsto_sub_atTop_nat 1)).trans isBigO_inv_sq_sub_nat).congr'
      ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    dsimp only [Function.comp_apply]
    rw [Nat.sub_add_cancel hm, show ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 by omega]
  refine ((h1.add h2).const_mul_left (Real.pi * x / 2)).congr' ?_
    (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m _
  have hw := besselJ_add_one_mul_besselYInt_sub (m : ℤ) hx
  have hrec := besselYInt_sub_one_add (m : ℤ) hx
  rw [show ((m : ℤ) + 1 : ℤ) = ((m + 1 : ℕ) : ℤ) by omega] at hw hrec
  rw [Int.cast_natCast, Int.cast_natCast] at hw
  rw [Int.cast_natCast] at hrec
  have h1' : besselYInt ((m : ℤ) - 1) x = 2 * (m : ℝ) / x * besselYInt (m : ℤ) x -
      besselYInt ((m + 1 : ℕ) : ℤ) x := by linarith
  have h2' : besselJ (m : ℝ) x * besselYInt ((m + 1 : ℕ) : ℤ) x =
      besselJ ((m + 1 : ℕ) : ℝ) x * besselYInt (m : ℤ) x - 2 / (Real.pi * x) := by linarith
  rw [h1', show Real.pi * x / 2 * (besselJ ((m + 1 : ℕ) : ℝ) x * besselYInt (m : ℤ) x +
      besselJ (m : ℝ) x * (2 * (m : ℝ) / x * besselYInt (m : ℤ) x -
        besselYInt ((m + 1 : ℕ) : ℤ) x)) =
      Real.pi * x / 2 * (besselJ ((m + 1 : ℕ) : ℝ) x * besselYInt (m : ℤ) x -
        besselJ (m : ℝ) x * besselYInt ((m + 1 : ℕ) : ℤ) x) +
      Real.pi * (m : ℝ) * besselJ (m : ℝ) x * besselYInt (m : ℤ) x by
    field_simp [hx.ne']; ring, h2']
  field_simp [hx.ne', Real.pi_ne_zero]; ring

private lemma isBigO_pi_mul_deriv_besselJ_mul_deriv_besselYInt_sub {x : ℝ} (hx : 0 < x) :
    (fun m : ℕ ↦ Real.pi * x / 2 * deriv (besselJ (m : ℝ)) x * deriv (besselYInt m) x -
        (m : ℝ) / (2 * x)) =O[atTop] (fun m : ℕ ↦ (m : ℝ)⁻¹) := by
  have hprod0 := isBigO_pi_mul_besselJ_mul_besselYInt_add_one hx
  have ht1 : (fun m : ℕ ↦ (m : ℝ) / (2 * x) *
      (Real.pi * (m : ℝ) * besselJ m x * besselYInt m x + 1)) =O[atTop]
      (fun m : ℕ ↦ (m : ℝ)⁻¹) := by
    have hm_o : (fun m : ℕ ↦ (m : ℝ) / (2 * x)) =O[atTop] (fun m : ℕ ↦ (m : ℝ)) :=
      (isBigO_refl (fun m : ℕ ↦ (m : ℝ)) atTop).const_mul_left (1 / (2 * x)) |>.congr_left
        fun _ ↦ by ring
    refine (hm_o.mul hprod0).congr' (Eventually.of_forall fun _ ↦ rfl) ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    field_simp [(by exact_mod_cast (Nat.ne_of_gt hm) : (m : ℝ) ≠ 0)]
  have ht2 : (fun m : ℕ ↦ Real.pi * (m : ℝ) * (besselJ ((m + 1 : ℕ) : ℝ) x * besselYInt m x))
      =O[atTop] (fun m : ℕ ↦ (m : ℝ)⁻¹) := by
    have hm_o : (fun m : ℕ ↦ Real.pi * (m : ℝ)) =O[atTop] (fun m : ℕ ↦ (m : ℝ)) :=
      (isBigO_refl (fun m : ℕ ↦ (m : ℝ)) atTop).const_mul_left Real.pi
    refine (hm_o.mul (isBigO_besselJ_succ_mul_besselYInt hx)).congr'
      (Eventually.of_forall fun _ ↦ rfl) ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    field_simp [(by exact_mod_cast (Nat.ne_of_gt hm) : (m : ℝ) ≠ 0)]
  have ht3 : (fun m : ℕ ↦ Real.pi * x / 2 *
      (besselJ ((m + 1 : ℕ) : ℝ) x * besselYInt ((m + 1 : ℕ) : ℤ) x)) =O[atTop]
      (fun m : ℕ ↦ (m : ℝ)⁻¹) := by
    have hshift :
        (fun m : ℕ ↦ Real.pi * ((m + 1 : ℕ) : ℝ) *
          besselJ ((m + 1 : ℕ) : ℝ) x * besselYInt ((m + 1 : ℕ) : ℤ) x + 1) =O[atTop]
          (fun _ : ℕ ↦ (1 : ℝ)) := by
      refine (hprod0.comp_tendsto (tendsto_add_atTop_nat 1)).trans (IsBigO.of_bound 1
        (Eventually.of_forall fun m ↦ ?_))
      have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
        have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 m
        nlinarith
      have hpos_m1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ 2 := by positivity
      dsimp only [Function.comp_apply]
      rw [Real.norm_of_nonneg (div_nonneg one_pos.le hpos_m1.le), norm_one, one_mul]
      exact (div_le_one hpos_m1).mpr h1
    have hbdd : (fun m : ℕ ↦ Real.pi * ((m + 1 : ℕ) : ℝ) *
        besselJ ((m + 1 : ℕ) : ℝ) x * besselYInt ((m + 1 : ℕ) : ℤ) x) =O[atTop]
        (fun _ : ℕ ↦ (1 : ℝ)) := by
      simpa using hshift.sub (isBigO_refl (fun _ : ℕ ↦ (1 : ℝ)) atTop)
    have hinv1 : (fun m : ℕ ↦ (x / (2 * ((m + 1 : ℕ) : ℝ)))) =O[atTop]
        (fun m : ℕ ↦ (m : ℝ)⁻¹) := by
      refine IsBigO.of_bound (x / 2) ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
      rw [Real.norm_of_nonneg (by positivity), norm_inv, Real.norm_natCast]
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
      have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
      calc x / (2 * ((m + 1 : ℕ) : ℝ)) = (x / 2) * (((m + 1 : ℕ) : ℝ))⁻¹ := by ring
        _ ≤ (x / 2) * (m : ℝ)⁻¹ := by gcongr
    refine (hbdd.mul hinv1).congr' ?_ (Eventually.of_forall fun _ ↦ one_mul _)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m _
    field_simp [(by positivity : ((m + 1 : ℕ) : ℝ) ≠ 0)]
  refine ((ht1.sub ht2).add ht3).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m _
  have hw := besselJ_add_one_mul_besselYInt_sub (m : ℤ) hx
  rw [show ((m : ℤ) + 1 : ℤ) = ((m + 1 : ℕ) : ℤ) by omega, Int.cast_natCast,
    Int.cast_natCast] at hw
  have h2' : besselJ (m : ℝ) x * besselYInt ((m + 1 : ℕ) : ℤ) x =
      besselJ ((m + 1 : ℕ) : ℝ) x * besselYInt (m : ℤ) x - 2 / (Real.pi * x) := by linarith
  rw [deriv_besselJ (m : ℝ) hx, deriv_besselYInt (m : ℤ) hx,
    show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring,
    show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by omega, Int.cast_natCast]
  calc (m : ℝ) / (2 * x) * (Real.pi * (m : ℝ) * besselJ (m : ℝ) x * besselYInt (m : ℤ) x + 1) -
        Real.pi * (m : ℝ) * (besselJ ((m + 1 : ℕ) : ℝ) x * besselYInt (m : ℤ) x) +
        Real.pi * x / 2 * (besselJ ((m + 1 : ℕ) : ℝ) x * besselYInt ((m + 1 : ℕ) : ℤ) x)
      = Real.pi * x / 2 * ((m : ℝ) / x * besselJ (m : ℝ) x - besselJ ((m + 1 : ℕ) : ℝ) x) *
          (-besselYInt ((m + 1 : ℕ) : ℤ) x + (m : ℝ) / x * besselYInt (m : ℤ) x) -
          (m : ℝ) / (2 * x) +
          Real.pi * (m : ℝ) / 2 * (besselJ (m : ℝ) x * besselYInt ((m + 1 : ℕ) : ℤ) x -
            (besselJ ((m + 1 : ℕ) : ℝ) x * besselYInt (m : ℤ) x - 2 / (Real.pi * x))) := by
        field_simp [hx.ne', Real.pi_ne_zero]; ring
    _ = Real.pi * x / 2 * ((m : ℝ) / x * besselJ (m : ℝ) x - besselJ ((m + 1 : ℕ) : ℝ) x) *
          (-besselYInt ((m + 1 : ℕ) : ℤ) x + (m : ℝ) / x * besselYInt (m : ℤ) x) -
          (m : ℝ) / (2 * x) := by rw [h2', sub_self, mul_zero, add_zero]

private lemma isBigO_besselJ_sq {x : ℝ} (hx : 0 < x) :
    (fun m : ℕ ↦ (besselJ (m : ℝ) x) ^ 2) =O[atTop] (fun m : ℕ ↦ 1 / (m : ℝ) ^ 2) := by
  have ht : Tendsto (fun m : ℕ ↦ ((x / 2) ^ 2) ^ m / (m.factorial : ℝ)) atTop (𝓝 0) :=
    (summable_pow_div_factorial ((x / 2) ^ 2)).tendsto_atTop_zero
  have hfac : (fun m : ℕ ↦ 1 / (m.factorial : ℝ)) =O[atTop] (fun m : ℕ ↦ 1 / (m : ℝ) ^ 2) := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      mul_one_div, div_le_div_iff₀ (by positivity) hm_pos]
    linarith [sq_le_two_mul_factorial hm]
  refine (IsBigO.of_bound 1 ?_).trans
    (((ht.isBigO_one ℝ).mul hfac).congr_right fun _ ↦ one_mul _)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m _
  have hbJ := abs_besselJ_int_le_pow_div_factorial (m : ℤ) (half_pos hx).le
  rw [Int.natAbs_natCast, Int.cast_natCast, show 2 * (x / 2) = x by ring] at hbJ
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity), one_mul, ← sq_abs]
  calc |besselJ (m : ℝ) x| ^ 2
      ≤ ((x / 2) ^ m / (m.factorial : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hbJ 2
    _ = ((x / 2) ^ 2) ^ m / (m.factorial : ℝ) * (1 / (m.factorial : ℝ)) := by
        rw [div_pow, ← pow_mul, mul_comm m 2, pow_mul]; ring

private lemma isBigO_deriv_besselJ_sq {x : ℝ} (hx : 0 < x) :
    (fun m : ℕ ↦ (deriv (besselJ (m : ℝ)) x) ^ 2) =O[atTop] (fun m : ℕ ↦ (m : ℝ)⁻¹) := by
  have ht : Tendsto (fun m : ℕ ↦ ((x / 2) ^ 2) ^ (m - 1) / ((m - 1).factorial : ℝ))
      atTop (𝓝 0) :=
    ((summable_pow_div_factorial ((x / 2) ^ 2)).tendsto_atTop_zero).comp (tendsto_sub_atTop_nat 1)
  refine (IsBigO.of_bound ((1 / 2 + (x / 2) ^ 2) ^ 2) ?_).trans
    (((ht.isBigO_one ℝ).mul isBigO_inv_pred_factorial).congr_right fun _ ↦ one_mul _)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  have hdJ := abs_deriv_besselJ_natCast_le hx hm
  have hsq_eq : ((x / 2) ^ (m - 1) / ((m - 1).factorial : ℝ)) ^ 2 =
      ((x / 2) ^ 2) ^ (m - 1) / ((m - 1).factorial : ℝ) * (((m - 1).factorial : ℝ))⁻¹ := by
    rw [div_pow, show ((x / 2) ^ (m - 1)) ^ 2 = ((x / 2) ^ 2) ^ (m - 1) by
      rw [← pow_mul, mul_comm, pow_mul], sq]
    ring
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity), ← sq_abs]
  calc |deriv (besselJ (m : ℝ)) x| ^ 2
      ≤ ((1 / 2 + (x / 2) ^ 2) * ((x / 2) ^ (m - 1) / ((m - 1).factorial : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hdJ 2
    _ = (1 / 2 + (x / 2) ^ 2) ^ 2 *
          (((x / 2) ^ 2) ^ (m - 1) / ((m - 1).factorial : ℝ) * (((m - 1).factorial : ℝ))⁻¹) := by
        rw [mul_pow, hsq_eq]

end Real

namespace Complex

/-- **Large-order expansion of `-(π x / 2) J_n(x) H_n^{(2)}(x)`** (`0 < x`):
`-(π x / 2) J_n(x) H_n^{(2)}(x) - (-(i x) / (2 (1 + |n|))) = O((1 + |n|)^(-2))`
along `Filter.cofinite`. -/
theorem isBigO_besselJ_mul_hankelH2Int_sub {x : ℝ} (hx : 0 < x) :
    (fun n : ℤ ↦
        -(Real.pi * x / 2 : ℂ) * (Real.besselJ n x : ℂ) * hankelH2Int n x -
          (-(I * x) / (2 * (1 + |(n : ℝ)|))))
      =O[cofinite] (fun n : ℤ ↦ (1 + |(n : ℝ)|) ^ (-2 : ℝ)) := by
  have hnat :
      (fun m : ℕ ↦
          -(Real.pi * x / 2 : ℂ) * (Real.besselJ m x : ℂ) * hankelH2Int m x -
            (-(I * x) / (2 * (1 + (m : ℝ)))))
        =O[atTop] (fun m : ℕ ↦ (1 + (m : ℝ)) ^ (-2 : ℝ)) := by
    have hre : (fun m : ℕ ↦ ((-(Real.pi * x / 2) * (Real.besselJ (m : ℝ) x) ^ 2 : ℝ) : ℂ))
        =O[atTop] (fun m : ℕ ↦ (1 + (m : ℝ)) ^ (-2 : ℝ)) :=
      ofReal_isBigO
        (((Real.isBigO_besselJ_sq hx).const_mul_left (-(Real.pi * x / 2))).trans
          isBigO_inv_sq_nat_rpow_neg_two)
    have him1 : (fun m : ℕ ↦
        I * ((((x / 2) * ((Real.pi * (m : ℝ) * Real.besselJ m x * Real.besselYInt m x + 1) /
          (m : ℝ)) : ℝ) : ℂ)))
        =O[atTop] (fun m : ℕ ↦ (1 + (m : ℝ)) ^ (-2 : ℝ)) := by
      have hdiv_m : (fun m : ℕ ↦
          (Real.pi * (m : ℝ) * Real.besselJ m x * Real.besselYInt m x + 1) / (m : ℝ))
          =O[atTop] (fun m : ℕ ↦ (1 + (m : ℝ)) ^ (-2 : ℝ)) :=
        (((Real.isBigO_pi_mul_besselJ_mul_besselYInt_add_one hx).mul
          isBigO_inv_nat_le_one).congr'
          (Eventually.of_forall fun _ ↦ by ring) (Eventually.of_forall fun _ ↦ mul_one _)).trans
          isBigO_inv_sq_nat_rpow_neg_two
      exact (ofReal_isBigO (hdiv_m.const_mul_left (x / 2))).const_mul_left I
    have him2 : (fun m : ℕ ↦
        (-(I * x / 2)) * (((1 / (m : ℝ) - 1 / (1 + (m : ℝ)) : ℝ) : ℂ)))
        =O[atTop] (fun m : ℕ ↦ (1 + (m : ℝ)) ^ (-2 : ℝ)) :=
      (ofReal_isBigO isBigO_inv_sub_inv_one_add_nat).const_mul_left (-(I * x / 2))
    refine ((hre.add him1).add him2).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have hmc : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by exact_mod_cast (Nat.ne_of_gt hm))
    have h1m : (1 + (m : ℂ)) ≠ 0 := by
      have : (0 : ℝ) < 1 + m := by positivity
      exact_mod_cast this.ne'
    rw [hankelH2Int_def, Int.cast_natCast]; push_cast; field_simp [hmc, h1m]; ring
  refine (hnat.comp_tendsto tendsto_natAbs_cofinite).congr'
    (Eventually.of_forall fun n ↦ ?_)
    (Eventually.of_forall fun n ↦ by dsimp only [Function.comp_apply]; rw [abs_intCast_real])
  dsimp only [Function.comp_apply]
  rw [besselJ_eq_intParitySign_mul_natAbs n x, hankelH2Int_eq_intParitySign_mul_natAbs n x,
    abs_intCast_real]
  have hsq : (intParitySign n : ℂ) * (intParitySign n : ℂ) = 1 := by
    rw [← ofReal_mul, intParitySign_sq, ofReal_one]
  simp only [ofReal_mul]
  linear_combination (Real.pi * (x : ℂ) / 2) * (Real.besselJ (n.natAbs : ℝ) x : ℂ) *
    hankelH2Int n.natAbs x * hsq

/-- **Large-order limit of `|n| (-(π x / 2) J_n(x) H_n^{(2)}(x))`** (`0 < x`):
converges to `-(i x) / 2` along `Filter.cofinite`. -/
theorem tendsto_abs_mul_besselJ_mul_hankelH2Int {x : ℝ} (hx : 0 < x) :
    Tendsto
      (fun n : ℤ ↦
        ((|(n : ℝ)| : ℝ) : ℂ) *
          (-(Real.pi * x / 2 : ℂ) * (Real.besselJ n x : ℂ) * hankelH2Int n x))
      cofinite (𝓝 (-(I * x) / 2)) :=
  (tendsto_abs_mul_of_isBigO
    (P := fun n : ℤ ↦ -(Real.pi * x / 2 : ℂ) * (Real.besselJ n x : ℂ) * hankelH2Int n x)
    (a := -(I * x)) (by
      refine (isBigO_besselJ_mul_hankelH2Int_sub hx).congr_left fun n ↦ ?_
      rw [Complex.coe_algebraMap]
      simp only [Complex.ofReal_add, Complex.ofReal_one])).congr fun n ↦ by
    rw [Complex.coe_algebraMap]

/-- **Large-order expansion of `-(π x / 2) J_n'(x) (H_n^{(2)})'(x)`** (`0 < x`):
`-(π x / 2) J_n'(x) (H_n^{(2)})'(x) - (i |n|) / (2 x) = O((1 + |n|)^(-1))`
along `Filter.cofinite`. -/
theorem isBigO_deriv_besselJ_mul_deriv_hankelH2Int_sub {x : ℝ} (hx : 0 < x) :
    (fun n : ℤ ↦
        -(Real.pi * x / 2 : ℂ) * ((deriv (Real.besselJ (n : ℝ)) x : ℝ) : ℂ) *
            deriv (hankelH2Int n) x -
          (I * |(n : ℝ)|) / (2 * x))
      =O[cofinite] (fun n : ℤ ↦ (1 + |(n : ℝ)|) ^ (-1 : ℝ)) := by
  have hnat :
      (fun m : ℕ ↦
          -(Real.pi * x / 2 : ℂ) * ((deriv (Real.besselJ (m : ℝ)) x : ℝ) : ℂ) *
              deriv (hankelH2Int m) x -
            (I * (m : ℝ)) / (2 * x))
        =O[atTop] (fun m : ℕ ↦ (1 + (m : ℝ)) ^ (-1 : ℝ)) := by
    have hre : (fun m : ℕ ↦
        ((-(Real.pi * x / 2) * (deriv (Real.besselJ (m : ℝ)) x) ^ 2 : ℝ) : ℂ))
        =O[atTop] (fun m : ℕ ↦ (1 + (m : ℝ)) ^ (-1 : ℝ)) :=
      ofReal_isBigO
        (((Real.isBigO_deriv_besselJ_sq hx).const_mul_left (-(Real.pi * x / 2))).trans
          isBigO_inv_nat_rpow_neg_one)
    have him : (fun m : ℕ ↦
        I * (((Real.pi * x / 2 * deriv (Real.besselJ (m : ℝ)) x * deriv (Real.besselYInt m) x -
          (m : ℝ) / (2 * x) : ℝ) : ℂ)))
        =O[atTop] (fun m : ℕ ↦ (1 + (m : ℝ)) ^ (-1 : ℝ)) :=
      (ofReal_isBigO
        ((Real.isBigO_pi_mul_deriv_besselJ_mul_deriv_besselYInt_sub hx).trans
          isBigO_inv_nat_rpow_neg_one)).const_mul_left I
    refine (hre.add him).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m _
    rw [deriv_hankelH2Int_eq_sub (m : ℤ) hx, Int.cast_natCast]; push_cast; ring
  refine (hnat.comp_tendsto tendsto_natAbs_cofinite).congr'
    (Eventually.of_forall fun n ↦ ?_)
    (Eventually.of_forall fun n ↦ by dsimp only [Function.comp_apply]; rw [abs_intCast_real])
  dsimp only [Function.comp_apply]
  rw [deriv_besselJ_eq_intParitySign_mul_natAbs n x,
    deriv_hankelH2Int_eq_intParitySign_mul_natAbs n hx, abs_intCast_real]
  have hsq : (intParitySign n : ℂ) * (intParitySign n : ℂ) = 1 := by
    rw [← ofReal_mul, intParitySign_sq, ofReal_one]
  simp only [ofReal_mul]
  linear_combination (Real.pi * (x : ℂ) / 2) *
    ((deriv (Real.besselJ (n.natAbs : ℝ)) x : ℝ) : ℂ) *
    deriv (hankelH2Int n.natAbs) x * hsq

/-- **Large-order limit of `(-(π x / 2) J_n'(x) (H_n^{(2)})'(x)) / |n|`** (`0 < x`):
converges to `i / (2 x)` along `Filter.cofinite`. -/
theorem tendsto_deriv_besselJ_mul_deriv_hankelH2Int_div_abs {x : ℝ} (hx : 0 < x) :
    Tendsto
      (fun n : ℤ ↦
        (-(Real.pi * x / 2 : ℂ) * ((deriv (Real.besselJ (n : ℝ)) x : ℝ) : ℂ) *
            deriv (hankelH2Int n) x) /
          ((|(n : ℝ)| : ℝ) : ℂ))
      cofinite (𝓝 (I / (2 * x))) :=
  (tendsto_div_abs_of_isBigO
    (Q := fun n : ℤ ↦
      -(Real.pi * x / 2 : ℂ) * ((deriv (Real.besselJ (n : ℝ)) x : ℝ) : ℂ) *
        deriv (hankelH2Int n) x)
    (b := I / (2 * x)) (by
      refine (isBigO_deriv_besselJ_mul_deriv_hankelH2Int_sub hx).congr_left fun n ↦ ?_
      rw [Complex.coe_algebraMap]
      ring)).congr fun n ↦ by
    rw [Complex.coe_algebraMap]

/-- **Calderón cross-product asymptotic for `(J_n, H_n^{(2)})`** (`0 < x`):
`(-(π x / 2) J_n(x) H_n^{(2)}(x)) (-(π x / 2) J_n'(x) (H_n^{(2)})'(x)) - 1 / 4 =
O((1 + |n|)^(-1))` along `Filter.cofinite`. -/
theorem isBigO_calderon_hankelH2Int_sub_quarter {x : ℝ} (hx : 0 < x) :
    (fun n : ℤ ↦
        (-(Real.pi * x / 2 : ℂ) * (Real.besselJ n x : ℂ) * hankelH2Int n x) *
            (-(Real.pi * x / 2 : ℂ) * ((deriv (Real.besselJ (n : ℝ)) x : ℝ) : ℂ) *
              deriv (hankelH2Int n) x) -
          (1 / 4 : ℂ))
      =O[cofinite] (fun n : ℤ ↦ (1 + |(n : ℝ)|) ^ (-1 : ℝ)) := by
  refine isBigO_calderon_cross_product (a := -(I * x)) (b := I / x) ?_ ?_ ?_
  · have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
    field_simp [hxc]; linear_combination -I_sq
  · refine (isBigO_besselJ_mul_hankelH2Int_sub hx).congr_left fun n ↦ ?_
    rw [Complex.coe_algebraMap]
    simp only [Complex.ofReal_add, Complex.ofReal_one]
  · refine (isBigO_deriv_besselJ_mul_deriv_hankelH2Int_sub hx).congr_left fun n ↦ ?_
    rw [Complex.coe_algebraMap]; ring

/-- **Calderón cross-product limit for `(J_n, H_n^{(2)})`** (`0 < x`):
converges to `1 / 4` along `Filter.cofinite`. -/
theorem tendsto_calderon_hankelH2Int {x : ℝ} (hx : 0 < x) :
    Tendsto
      (fun n : ℤ ↦
        (-(Real.pi * x / 2 : ℂ) * (Real.besselJ n x : ℂ) * hankelH2Int n x) *
          (-(Real.pi * x / 2 : ℂ) * ((deriv (Real.besselJ (n : ℝ)) x : ℝ) : ℂ) *
            deriv (hankelH2Int n) x))
      cofinite (𝓝 (1 / 4 : ℂ)) := by
  have h0 := (isBigO_calderon_hankelH2Int_sub_quarter hx).trans_tendsto
    (tendsto_one_add_abs_rpow_neg_cofinite zero_lt_one)
  simpa using h0.add (tendsto_const_nhds (x := (1 / 4 : ℂ)))

end Complex

/-! ### Section 2: Modified Bessel (`I_n`, `K_n`) strict signs and product asymptotics -/

namespace Real

/-- Unconditional strict positivity `0 < Real.besselI n y` for all `n : ℤ` and `0 < y`. -/
theorem besselI_intCast_pos (n : ℤ) {y : ℝ} (hy : 0 < y) : 0 < besselI n y := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [Int.cast_natCast]
    exact besselI_pos (by linarith [m.cast_nonneg (α := ℝ)]) hy
  · rw [Int.cast_neg, besselI_neg_int (m : ℤ) y, Int.cast_natCast]
    exact besselI_pos (by linarith [m.cast_nonneg (α := ℝ)]) hy

/-- Unconditional strict positivity `0 < Real.besselK n y` for all `n : ℤ` and `0 < y`. -/
theorem besselK_intCast_pos (n : ℤ) {y : ℝ} (hy : 0 < y) : 0 < besselK n y :=
  besselK_pos (n : ℝ) hy

/-- Unconditional strict positivity `0 < deriv (Real.besselI n) y` for all `n : ℤ` and `0 < y`. -/
theorem deriv_besselI_intCast_pos (n : ℤ) {y : ℝ} (hy : 0 < y) :
    0 < deriv (besselI (n : ℝ)) y := by
  rw [deriv_besselI_int_eq_add_div n y,
    show (n : ℝ) - 1 = ((n - 1 : ℤ) : ℝ) by push_cast; ring,
    show (n : ℝ) + 1 = ((n + 1 : ℤ) : ℝ) by push_cast; ring]
  exact div_pos (add_pos (besselI_intCast_pos (n - 1) hy) (besselI_intCast_pos (n + 1) hy)) two_pos

/-- Strict negativity `deriv (Real.besselK ν) y < 0` for all `ν : ℝ` and `0 < y`. -/
theorem deriv_besselK_neg (ν : ℝ) {y : ℝ} (hy : 0 < y) : deriv (besselK ν) y < 0 := by
  rw [deriv_besselK_eq_neg_add_div ν hy]
  exact div_neg_of_neg_of_pos
    (neg_neg_of_pos (add_pos (besselK_pos (ν - 1) hy) (besselK_pos (ν + 1) hy))) two_pos

/-- Strict negativity `deriv (Real.besselK n) y < 0` for all `n : ℤ` and `0 < y`. -/
theorem deriv_besselK_intCast_neg (n : ℤ) {y : ℝ} (hy : 0 < y) :
    deriv (besselK (n : ℝ)) y < 0 :=
  deriv_besselK_neg (n : ℝ) hy

private lemma two_mul_besselI_mul_besselK_sub_one_eq (k : ℕ) {y : ℝ} (hy : 0 < y) :
    2 * (k : ℝ) * besselI k y * besselK k y - 1 =
      -y * (besselI k y * besselK ((k : ℝ) - 1) y + besselI ((k : ℝ) + 1) y * besselK k y) := by
  have hLom := besselI_mul_besselK_add_one_add (k : ℝ) hy
  have hrec := besselK_add_one_sub_besselK_sub_one (k : ℝ) hy
  field_simp [hy.ne'] at hLom hrec
  linear_combination hLom - besselI (k : ℝ) y * hrec

private lemma besselI_mul_besselK_lt_inv_two_mul {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : 0 < y) :
    besselI k y * besselK k y < 1 / (2 * (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  have hid := two_mul_besselI_mul_besselK_sub_one_eq k hy
  have hI0 := besselI_intCast_pos (k : ℤ) hy
  have hI1 := besselI_intCast_pos ((k + 1 : ℕ) : ℤ) hy
  rw [Int.cast_natCast] at hI0
  rw [Int.cast_natCast, Nat.cast_add, Nat.cast_one] at hI1
  have hrhs_pos : 0 < y * (besselI (k : ℝ) y * besselK ((k : ℝ) - 1) y +
      besselI ((k : ℝ) + 1) y * besselK (k : ℝ) y) :=
    mul_pos hy (add_pos (mul_pos hI0 (besselK_pos ((k : ℝ) - 1) hy))
      (mul_pos hI1 (besselK_pos (k : ℝ) hy)))
  rw [lt_div_iff₀ hk_pos]; linarith

private lemma besselI_add_one_mul_besselK_lt {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : 0 < y) :
    besselI ((k : ℝ) + 1) y * besselK k y < y / (4 * (k : ℝ) ^ 2) := by
  set σ : ℝ := (k : ℝ) + 1 / 2
  have hσ0 : 0 ≤ σ := by dsimp [σ]; positivity
  have hSeg := besselI_div_besselI_lt_div_add_sqrt hσ0 hy
  rw [show σ + 1 / 2 = (k : ℝ) + 1 by dsimp [σ]; ring,
    show σ - 1 / 2 = (k : ℝ) by dsimp [σ]; ring] at hSeg
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hden_gt : 2 * (k : ℝ) < σ + √(σ ^ 2 + y ^ 2) := by
    have hsq : σ ≤ √(σ ^ 2 + y ^ 2) := le_sqrt_of_sq_le (by linarith [sq_nonneg y])
    have hσ_eq : σ = (k : ℝ) + 1 / 2 := rfl
    linarith
  have hI0_pos : 0 < besselI (k : ℝ) y := by simpa using besselI_intCast_pos (k : ℤ) hy
  have hI1_lt : besselI ((k : ℝ) + 1) y < (y / (2 * (k : ℝ))) * besselI (k : ℝ) y :=
    (div_lt_iff₀ hI0_pos).mp (hSeg.trans (div_lt_div_of_pos_left hy (by positivity) hden_gt))
  have hIK := besselI_mul_besselK_lt_inv_two_mul hk hy
  have hK_pos := besselK_pos (k : ℝ) hy
  calc besselI ((k : ℝ) + 1) y * besselK (k : ℝ) y
      < ((y / (2 * (k : ℝ))) * besselI (k : ℝ) y) * besselK (k : ℝ) y :=
        mul_lt_mul_of_pos_right hI1_lt hK_pos
    _ = (y / (2 * (k : ℝ))) * (besselI (k : ℝ) y * besselK (k : ℝ) y) := by ring
    _ < (y / (2 * (k : ℝ))) * (1 / (2 * (k : ℝ))) :=
        mul_lt_mul_of_pos_left hIK (by positivity)
    _ = y / (4 * (k : ℝ) ^ 2) := by ring

/-- **Large-order modified Bessel Wronskian product asymptotic** (`0 < y`):
`2 m I_m(y) K_m(y) - 1 = O(1 / m^2)` as `m → ∞`. -/
theorem isBigO_two_mul_besselI_mul_besselK_sub_one {y : ℝ} (hy : 0 < y) :
    (fun m : ℕ ↦ 2 * (m : ℝ) * besselI m y * besselK m y - 1) =O[atTop]
      (fun m : ℕ ↦ 1 / ((m : ℝ) ^ 2)) := by
  have ht1 : (fun m : ℕ ↦ besselI ((m : ℝ) + 1) y * besselK (m : ℝ) y) =O[atTop]
      (fun m : ℕ ↦ 1 / (m : ℝ) ^ 2) := by
    refine IsBigO.of_bound (y / 4) ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have hpos : 0 < besselI ((m : ℝ) + 1) y * besselK (m : ℝ) y := by
      have hI := besselI_intCast_pos ((m + 1 : ℕ) : ℤ) hy
      rw [Int.cast_natCast, Nat.cast_add, Nat.cast_one] at hI
      exact mul_pos hI (besselK_pos (m : ℝ) hy)
    rw [Real.norm_of_nonneg hpos.le, Real.norm_of_nonneg (by positivity)]
    exact (besselI_add_one_mul_besselK_lt hm hy).le.trans_eq (by ring)
  have ht2 : (fun m : ℕ ↦ besselI (m : ℝ) y * besselK ((m : ℝ) - 1) y) =O[atTop]
      (fun m : ℕ ↦ 1 / (m : ℝ) ^ 2) := by
    refine ((ht1.comp_tendsto (tendsto_sub_atTop_nat 1)).trans isBigO_inv_sq_sub_nat).congr'
      ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    dsimp only [Function.comp_apply]; rw [Nat.cast_sub hm, Nat.cast_one, sub_add_cancel]
  refine ((ht2.add ht1).const_mul_left (-y)).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m _
  exact (two_mul_besselI_mul_besselK_sub_one_eq m hy).symm

private lemma besselI_intCast_eq_natAbs (n : ℤ) (y : ℝ) :
    besselI (n : ℝ) y = besselI (n.natAbs : ℝ) y := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simp
  · rw [Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg, besselI_neg_int (m : ℤ) y,
      Int.cast_natCast]

private lemma deriv_besselI_intCast_eq_natAbs (n : ℤ) (y : ℝ) :
    deriv (besselI (n : ℝ)) y = deriv (besselI (n.natAbs : ℝ)) y := by
  rw [funext (besselI_intCast_eq_natAbs n)]

private lemma besselK_intCast_eq_natAbs (n : ℤ) (y : ℝ) :
    besselK (n : ℝ) y = besselK (n.natAbs : ℝ) y := by
  rw [← abs_intCast_real, besselK_abs_left]

private lemma deriv_besselK_intCast_eq_natAbs (n : ℤ) (y : ℝ) :
    deriv (besselK (n : ℝ)) y = deriv (besselK (n.natAbs : ℝ)) y := by
  rw [funext (besselK_intCast_eq_natAbs n)]

/-- **Large-order expansion of `-y I_n(y) K_n(y)`** (`0 < y`):
`-y I_n(y) K_n(y) - (-y / (2 (1 + |n|))) = O((1 + |n|)^(-2))` along `Filter.cofinite`. -/
theorem isBigO_besselI_mul_besselK_sub {y : ℝ} (hy : 0 < y) :
    (fun n : ℤ ↦ -(y : ℝ) * besselI n y * besselK n y - (-y / (2 * (1 + |(n : ℝ)|))))
      =O[cofinite] (fun n : ℤ ↦ (1 + |(n : ℝ)|) ^ (-2 : ℝ)) := by
  have hnat :
      (fun m : ℕ ↦ -y * besselI m y * besselK m y - (-y / (2 * (1 + (m : ℝ)))))
        =O[atTop] (fun m : ℕ ↦ (1 + (m : ℝ)) ^ (-2 : ℝ)) := by
    have hdiv_m : (fun m : ℕ ↦
        (-y / 2) * ((2 * (m : ℝ) * besselI m y * besselK m y - 1) / (m : ℝ)))
        =O[atTop] (fun m : ℕ ↦ (1 + (m : ℝ)) ^ (-2 : ℝ)) :=
      (((((isBigO_two_mul_besselI_mul_besselK_sub_one hy).mul isBigO_inv_nat_le_one).congr'
        (Eventually.of_forall fun _ ↦ by ring)
        (Eventually.of_forall fun _ ↦ mul_one _)).trans
        isBigO_inv_sq_nat_rpow_neg_two).const_mul_left (-y / 2))
    have hshift : (fun m : ℕ ↦ (-y / 2) * (1 / (m : ℝ) - 1 / (1 + (m : ℝ))))
        =O[atTop] (fun m : ℕ ↦ (1 + (m : ℝ)) ^ (-2 : ℝ)) :=
      isBigO_inv_sub_inv_one_add_nat.const_mul_left (-y / 2)
    refine (hdiv_m.add hshift).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
    have h1m : (1 + (m : ℝ)) ≠ 0 := by positivity
    field_simp [hm0, h1m]; ring
  refine (hnat.comp_tendsto tendsto_natAbs_cofinite).congr'
    (Eventually.of_forall fun n ↦ ?_)
    (Eventually.of_forall fun n ↦ by dsimp only [Function.comp_apply]; rw [abs_intCast_real])
  dsimp only [Function.comp_apply]
  rw [besselI_intCast_eq_natAbs n y, besselK_intCast_eq_natAbs n y, abs_intCast_real]

/-- **Large-order limit of `|n| (-y I_n(y) K_n(y))`** (`0 < y`):
converges to `-y / 2` along `Filter.cofinite`. -/
theorem tendsto_abs_mul_besselI_mul_besselK {y : ℝ} (hy : 0 < y) :
    Tendsto (fun n : ℤ ↦ |(n : ℝ)| * (-(y : ℝ) * besselI n y * besselK n y))
      cofinite (𝓝 (-y / 2)) :=
  tendsto_abs_mul_of_isBigO (a := -y) (by
    simpa [Algebra.algebraMap_self] using isBigO_besselI_mul_besselK_sub hy)

/-- **Large-order expansion of `y I_n'(y) K_n'(y)`** (`0 < y`):
`y I_n'(y) K_n'(y) - (-|n| / (2 y)) = O((1 + |n|)^(-1))` along `Filter.cofinite`. -/
theorem isBigO_deriv_besselI_mul_deriv_besselK_sub {y : ℝ} (hy : 0 < y) :
    (fun n : ℤ ↦
        (y : ℝ) * deriv (besselI (n : ℝ)) y * deriv (besselK (n : ℝ)) y - (-|(n : ℝ)| / (2 * y)))
      =O[cofinite] (fun n : ℤ ↦ (1 + |(n : ℝ)|) ^ (-1 : ℝ)) := by
  have hnat :
      (fun m : ℕ ↦
          y * deriv (besselI (m : ℝ)) y * deriv (besselK (m : ℝ)) y - (-(m : ℝ) / (2 * y)))
        =O[atTop] (fun m : ℕ ↦ (1 + (m : ℝ)) ^ (-1 : ℝ)) := by
    have hprod0 := isBigO_two_mul_besselI_mul_besselK_sub_one hy
    have ht1 : (fun m : ℕ ↦ (m : ℝ) / (2 * y) * (2 * (m : ℝ) * besselI m y * besselK m y - 1))
        =O[atTop] (fun m : ℕ ↦ (m : ℝ)⁻¹) := by
      have hm_o : (fun m : ℕ ↦ (m : ℝ) / (2 * y)) =O[atTop] (fun m : ℕ ↦ (m : ℝ)) :=
        (isBigO_refl (fun m : ℕ ↦ (m : ℝ)) atTop).const_mul_left (1 / (2 * y)) |>.congr_left
          fun _ ↦ by ring
      refine (hm_o.mul hprod0).congr' (Eventually.of_forall fun _ ↦ rfl) ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
      field_simp [(by exact_mod_cast (Nat.ne_of_gt hm) : (m : ℝ) ≠ 0)]
    have ht2 : (fun m : ℕ ↦ 2 * (m : ℝ) * (besselI ((m : ℝ) + 1) y * besselK (m : ℝ) y))
        =O[atTop] (fun m : ℕ ↦ (m : ℝ)⁻¹) := by
      refine IsBigO.of_bound (y / 2) ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
      have hpos : 0 < 2 * (m : ℝ) * (besselI ((m : ℝ) + 1) y * besselK (m : ℝ) y) := by
        have hI := besselI_intCast_pos ((m + 1 : ℕ) : ℤ) hy
        rw [Int.cast_natCast, Nat.cast_add, Nat.cast_one] at hI
        exact mul_pos (mul_pos two_pos hm_pos) (mul_pos hI (besselK_pos (m : ℝ) hy))
      rw [Real.norm_of_nonneg hpos.le, norm_inv, Real.norm_natCast]
      calc 2 * (m : ℝ) * (besselI ((m : ℝ) + 1) y * besselK (m : ℝ) y)
          ≤ 2 * (m : ℝ) * (y / (4 * (m : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left (besselI_add_one_mul_besselK_lt hm hy).le (by positivity)
        _ = (y / 2) * (m : ℝ)⁻¹ := by field_simp [hm_pos.ne']; ring
    have ht3 : (fun m : ℕ ↦ y * (besselI ((m : ℝ) + 1) y * besselK ((m : ℝ) + 1) y))
        =O[atTop] (fun m : ℕ ↦ (m : ℝ)⁻¹) := by
      refine IsBigO.of_bound (y / 2) ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
      have hpos : 0 < y * (besselI ((m : ℝ) + 1) y * besselK ((m : ℝ) + 1) y) := by
        have hI := besselI_intCast_pos ((m + 1 : ℕ) : ℤ) hy
        rw [Int.cast_natCast, Nat.cast_add, Nat.cast_one] at hI
        exact mul_pos hy (mul_pos hI (besselK_pos ((m : ℝ) + 1) hy))
      have hIK := besselI_mul_besselK_lt_inv_two_mul (by omega : 1 ≤ m + 1) hy
      rw [Nat.cast_add, Nat.cast_one] at hIK
      rw [Real.norm_of_nonneg hpos.le, norm_inv, Real.norm_natCast]
      calc y * (besselI ((m : ℝ) + 1) y * besselK ((m : ℝ) + 1) y)
          ≤ y * (1 / (2 * ((m : ℝ) + 1))) := mul_le_mul_of_nonneg_left hIK.le hy.le
        _ ≤ y * (1 / (2 * (m : ℝ))) := by gcongr; linarith
        _ = (y / 2) * (m : ℝ)⁻¹ := by ring
    refine ((((ht1.add ht2).sub ht3).congr' ?_
      (Eventually.of_forall fun _ ↦ rfl)).trans isBigO_inv_nat_rpow_neg_one)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m _
    have hLom := besselI_mul_besselK_add_one_add (m : ℝ) hy
    have h2' : besselI (m : ℝ) y * besselK ((m : ℝ) + 1) y =
        1 / y - besselI ((m : ℝ) + 1) y * besselK (m : ℝ) y := by linarith
    rw [deriv_besselI (m : ℝ) hy.ne', deriv_besselK (m : ℝ) hy]
    calc (m : ℝ) / (2 * y) * (2 * (m : ℝ) * besselI (m : ℝ) y * besselK (m : ℝ) y - 1) +
          2 * (m : ℝ) * (besselI ((m : ℝ) + 1) y * besselK (m : ℝ) y) -
          y * (besselI ((m : ℝ) + 1) y * besselK ((m : ℝ) + 1) y)
        = y * (besselI ((m : ℝ) + 1) y + (m : ℝ) / y * besselI (m : ℝ) y) *
            ((m : ℝ) / y * besselK (m : ℝ) y - besselK ((m : ℝ) + 1) y) -
            (-(m : ℝ) / (2 * y)) +
            (m : ℝ) * (besselI (m : ℝ) y * besselK ((m : ℝ) + 1) y -
              (1 / y - besselI ((m : ℝ) + 1) y * besselK (m : ℝ) y)) := by
          field_simp [hy.ne']; ring
      _ = y * (besselI ((m : ℝ) + 1) y + (m : ℝ) / y * besselI (m : ℝ) y) *
            ((m : ℝ) / y * besselK (m : ℝ) y - besselK ((m : ℝ) + 1) y) -
            (-(m : ℝ) / (2 * y)) := by rw [h2', sub_self, mul_zero, add_zero]
  refine (hnat.comp_tendsto tendsto_natAbs_cofinite).congr'
    (Eventually.of_forall fun n ↦ ?_)
    (Eventually.of_forall fun n ↦ by dsimp only [Function.comp_apply]; rw [abs_intCast_real])
  dsimp only [Function.comp_apply]
  rw [deriv_besselI_intCast_eq_natAbs n y, deriv_besselK_intCast_eq_natAbs n y, abs_intCast_real]

/-- **Large-order limit of `(y I_n'(y) K_n'(y)) / |n|`** (`0 < y`):
converges to `-1 / (2 y)` along `Filter.cofinite`. -/
theorem tendsto_deriv_besselI_mul_deriv_besselK_div_abs {y : ℝ} (hy : 0 < y) :
    Tendsto
      (fun n : ℤ ↦ ((y : ℝ) * deriv (besselI (n : ℝ)) y * deriv (besselK (n : ℝ)) y) / |(n : ℝ)|)
      cofinite (𝓝 (-1 / (2 * y))) :=
  tendsto_div_abs_of_isBigO (b := -1 / (2 * y)) (by
    refine (isBigO_deriv_besselI_mul_deriv_besselK_sub hy).congr_left fun n ↦ ?_
    rw [Algebra.algebraMap_self, RingHom.id_apply]; ring)

/-- **Modified-Bessel Calderón cross-product asymptotic** (`0 < y`):
`(-y I_n(y) K_n(y)) (y I_n'(y) K_n'(y)) - 1 / 4 = O((1 + |n|)^(-1))` along `Filter.cofinite`. -/
theorem isBigO_calderon_besselI_besselK_sub_quarter {y : ℝ} (hy : 0 < y) :
    (fun n : ℤ ↦
        (-(y : ℝ) * besselI n y * besselK n y) *
            ((y : ℝ) * deriv (besselI (n : ℝ)) y * deriv (besselK (n : ℝ)) y) -
          (1 / 4 : ℝ))
      =O[cofinite] (fun n : ℤ ↦ (1 + |(n : ℝ)|) ^ (-1 : ℝ)) := by
  refine isBigO_calderon_cross_product (a := -y) (b := -(1 / y)) ?_ ?_ ?_
  · field_simp [hy.ne']
  · simpa [Algebra.algebraMap_self] using isBigO_besselI_mul_besselK_sub hy
  · refine (isBigO_deriv_besselI_mul_deriv_besselK_sub hy).congr_left fun n ↦ ?_
    rw [Algebra.algebraMap_self, RingHom.id_apply]; ring

/-- **Modified-Bessel Calderón cross-product limit** (`0 < y`):
converges to `1 / 4` along `Filter.cofinite`. -/
theorem tendsto_calderon_besselI_besselK {y : ℝ} (hy : 0 < y) :
    Tendsto
      (fun n : ℤ ↦
        (-(y : ℝ) * besselI n y * besselK n y) *
          ((y : ℝ) * deriv (besselI (n : ℝ)) y * deriv (besselK (n : ℝ)) y))
      cofinite (𝓝 (1 / 4 : ℝ)) := by
  have h0 := (isBigO_calderon_besselI_besselK_sub_quarter hy).trans_tendsto
    (tendsto_one_add_abs_rpow_neg_cofinite zero_lt_one)
  simpa using h0.add (tendsto_const_nhds (x := (1 / 4 : ℝ)))

end Real

end


