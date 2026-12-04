module

public import PaperLib.Analysis.CylinderFunction.Hankel
public import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.WeberBessel

import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.Wronskian

/-!
# Integer-Order Bridges, Large-Order Hankel Asymptotics, and Annular Decay

This module connects the complex-order cylinder functions `Complex.besselY`, `Complex.hankelH1`,
and `Complex.hankelH2` at integer orders along `(0, ∞)` to Neumann's real Weber–Bessel function
`Real.besselYInt` and the cylindrical Hankel functions `Complex.hankelH1Int` and
`Complex.hankelH2Int`, establishes large-order factorial-power asymptotics for `Real.besselYInt`,
`deriv (Real.besselYInt m)`, `deriv (Real.besselJ m)`, `Complex.hankelH2Int`, and
`deriv (Complex.hankelH2Int m)`, and proves exponential decay of incoming cylindrical Robin
reflection-transfer ratios on concentric annuli `0 < x₁ < x₂`.

## Main declarations

* `Real.besselYInt_eq_deriv_order_besselJ`, `Complex.besselY_intCast_ofReal_eq_besselYInt`,
  `Complex.hankelH1_intCast_ofReal_eq_hankelH1Int`,
  `Complex.hankelH2_intCast_ofReal_eq_hankelH2Int`,
  `Complex.deriv_besselY_intCast_ofReal_eq_deriv_besselYInt`,
  `Complex.deriv_hankelH1_intCast_ofReal_eq_deriv_hankelH1Int`,
  `Complex.deriv_hankelH2_intCast_ofReal_eq_deriv_hankelH2Int`: integer-order real-complex bridges
  on `(0, ∞)`.
* `Real.isBigO_besselYInt_div_factorial_pow_sub_one`, `Real.tendsto_besselYInt_div_factorial_pow`,
  `Real.isBigO_deriv_besselYInt_div_factorial_pow_sub_one`,
  `Real.tendsto_deriv_besselYInt_div_factorial_pow`,
  `Real.isBigO_deriv_besselJ_natCast_div_pow_div_factorial_sub_one`,
  `Complex.isBigO_hankelH2Int_div_factorial_pow_sub_one`,
  `Complex.tendsto_hankelH2Int_div_factorial_pow`,
  `Complex.isBigO_deriv_hankelH2Int_div_factorial_pow_sub_one`,
  `Complex.tendsto_deriv_hankelH2Int_div_factorial_pow`: large-order asymptotics and limits.
* `Complex.isBigO_robin_besselJ_div_hankelH2Int_mul_sq`,
  `Complex.isBigO_robin_deriv_besselJ_div_hankelH2Int_mul_deriv_sq`: annular Robin-ratio
  exponential decay across all `η_sh : ℂ`.
-/

public section

noncomputable section

open Filter Set Asymptotics
open scoped Nat Topology Real ContDiff

/-! ### Cofinite transfer, factorial helpers, and integer-order parity -/

private lemma tendsto_natAbs_cofinite : Tendsto Int.natAbs cofinite atTop := by
  rw [tendsto_atTop]
  intro N
  rw [eventually_cofinite]
  refine (Set.finite_Icc (-(N : ℤ)) (N : ℤ)).subset fun n hn ↦ ?_
  rw [Set.mem_ofPred_eq, not_le] at hn
  exact ⟨by omega, by omega⟩

private lemma abs_intCast_real (n : ℤ) : |(n : ℝ)| = (n.natAbs : ℝ) := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private lemma ofReal_isBigO {α : Type*} {l : Filter α} {f g : α → ℝ}
    (h : f =O[l] g) : (fun x ↦ (f x : ℂ)) =O[l] g := by
  rw [isBigO_iff] at h ⊢
  simpa only [Complex.norm_real] using h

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

private lemma isBigO_pow_div_factorial_sq (L : ℝ) :
    (fun m : ℕ ↦ (L ^ 2) ^ m / ((m.factorial : ℝ) * ((m - 1).factorial : ℝ)))
      =O[atTop] (fun m : ℕ ↦ (m : ℝ)⁻¹) := by
  have ht : Tendsto (fun m : ℕ ↦ (L ^ 2) ^ m / (m.factorial : ℝ)) atTop (𝓝 0) :=
    (Real.summable_pow_div_factorial (L ^ 2)).tendsto_atTop_zero
  exact ((ht.isBigO_one ℝ).mul isBigO_inv_pred_factorial).congr'
    (Eventually.of_forall fun _ ↦ by ring) (Eventually.of_forall fun _ ↦ one_mul _)

private def intParitySign (n : ℤ) : ℝ := if 0 ≤ n then 1 else (-1 : ℝ) ^ n.natAbs

private lemma intParitySign_sq (n : ℤ) : intParitySign n * intParitySign n = 1 := by
  dsimp only [intParitySign]
  split_ifs
  · ring
  · rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

private lemma intParitySign_ne_zero (n : ℤ) : intParitySign n ≠ 0 := fun h ↦ by
  have hsq := intParitySign_sq n; rw [h, zero_mul] at hsq; exact zero_ne_one hsq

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

/-! ### Section 1: Integer-order real-complex bridges -/

namespace Real

/-- Order-derivative formula for Neumann's Weber–Bessel function: for all `n : ℤ` and `0 < x`,
`Y_n(x) = (1 / π) (∂_κ J_κ(x)|_{κ = n} + (-1)^n ∂_κ J_κ(x)|_{κ = -n})`. -/
theorem besselYInt_eq_deriv_order_besselJ (n : ℤ) {x : ℝ} (hx : 0 < x) :
    besselYInt n x =
      (1 / Real.pi) *
        (deriv (fun κ : ℝ ↦ besselJ κ x) n +
          (-1 : ℝ) ^ n * deriv (fun κ : ℝ ↦ besselJ κ x) (-n)) := by
  have hnat : ∀ m : ℕ,
      besselYInt m x =
        (1 / Real.pi) *
          (deriv (fun κ : ℝ ↦ besselJ κ x) m +
            (-1 : ℝ) ^ m * deriv (fun κ : ℝ ↦ besselJ κ x) (-(m : ℝ))) := by
    intro m
    have hpos := hasSum_deriv_order_besselJ_natCast hx m
    have hneg := hasSum_deriv_order_besselJ_neg_natCast hx m
    rw [← besselYSingularNat_def m x] at hneg
    set L : ℝ := log (x / 2) + eulerMascheroniConstant
    have hJ := (hasSum_besselJ_natCast m x).mul_left (2 * L)
    have huniq := (hpos.add hneg).unique ((hJ.sub (hasSum_besselYSeriesNat m x)).congr_fun
      fun j ↦ by dsimp only [L]; ring)
    rw [besselYInt_natCast_of_pos m hx]
    field_simp [Real.pi_ne_zero]; linarith
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa [zpow_natCast] using hnat m
  · have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hinv : ((-1 : ℝ) ^ m)⁻¹ = (-1 : ℝ) ^ m := (eq_inv_of_mul_eq_one_left hsq).symm
    rw [besselYInt_neg_int, hnat m, Int.cast_neg, neg_neg, Int.cast_natCast, zpow_neg,
      zpow_natCast, hinv]
    linear_combination (1 / Real.pi) * deriv (fun κ : ℝ ↦ besselJ κ x) (-(m : ℝ)) * hsq

end Real

namespace Complex

/-- Integer-order real-complex bridge for `besselY`: for all `n : ℤ` and `0 < x`,
`Complex.besselY (n : ℂ) (x : ℂ) = (Real.besselYInt n x : ℂ)`. -/
theorem besselY_intCast_ofReal_eq_besselYInt (n : ℤ) {x : ℝ} (hx : 0 < x) :
    besselY (n : ℂ) (x : ℂ) = (Real.besselYInt n x : ℂ) := by
  rw [besselY_intCast n (ofReal_ne_zero.mpr hx.ne'), Real.besselYInt_eq_deriv_order_besselJ n hx]
  have hd1 := (Real.deriv_besselJ_order_ofReal hx (n : ℝ)).symm
  have hd2 := (Real.deriv_besselJ_order_ofReal hx (-(n : ℝ))).symm
  push_cast at hd1 hd2 ⊢; rw [hd1, hd2]

/-- Integer-order real-complex bridge for `hankelH1`: for all `n : ℤ` and `0 < x`,
`Complex.hankelH1 (n : ℂ) (x : ℂ) = Complex.hankelH1Int n x`. -/
theorem hankelH1_intCast_ofReal_eq_hankelH1Int (n : ℤ) {x : ℝ} (hx : 0 < x) :
    hankelH1 (n : ℂ) (x : ℂ) = hankelH1Int n x := by
  rw [hankelH1_eq (n : ℂ) (ofReal_ne_zero.mpr hx.ne'), hankelH1Int_def,
    Real.ofReal_besselJ_intCast n x, besselY_intCast_ofReal_eq_besselYInt n hx]

/-- Integer-order real-complex bridge for `hankelH2`: for all `n : ℤ` and `0 < x`,
`Complex.hankelH2 (n : ℂ) (x : ℂ) = Complex.hankelH2Int n x`. -/
theorem hankelH2_intCast_ofReal_eq_hankelH2Int (n : ℤ) {x : ℝ} (hx : 0 < x) :
    hankelH2 (n : ℂ) (x : ℂ) = hankelH2Int n x := by
  rw [hankelH2_eq (n : ℂ) (ofReal_ne_zero.mpr hx.ne'), hankelH2Int_def,
    Real.ofReal_besselJ_intCast n x, besselY_intCast_ofReal_eq_besselYInt n hx]

/-- Integer-order derivative bridge for `besselY` on `(0, ∞)`. -/
theorem deriv_besselY_intCast_ofReal_eq_deriv_besselYInt (n : ℤ) {x : ℝ} (hx : 0 < x) :
    deriv (besselY (n : ℂ)) (x : ℂ) = ((deriv (Real.besselYInt n) x : ℝ) : ℂ) := by
  rw [deriv_besselY_eq_sub_div (n : ℂ) (ofReal_mem_slitPlane.mpr hx),
    Real.deriv_besselYInt_eq_sub_div n hx,
    show (n : ℂ) - 1 = ((n - 1 : ℤ) : ℂ) by push_cast; ring,
    show (n : ℂ) + 1 = ((n + 1 : ℤ) : ℂ) by push_cast; ring,
    besselY_intCast_ofReal_eq_besselYInt (n - 1) hx,
    besselY_intCast_ofReal_eq_besselYInt (n + 1) hx]
  push_cast; rfl

/-- Integer-order derivative bridge for `hankelH1` on `(0, ∞)`. -/
theorem deriv_hankelH1_intCast_ofReal_eq_deriv_hankelH1Int (n : ℤ) {x : ℝ} (hx : 0 < x) :
    deriv (hankelH1 (n : ℂ)) (x : ℂ) = deriv (hankelH1Int n) x := by
  rw [(hasDerivAt_hankelH1_div (n : ℂ) (ofReal_mem_slitPlane.mpr hx)).deriv,
    deriv_hankelH1Int_eq_sub_div n hx,
    show (n : ℂ) - 1 = ((n - 1 : ℤ) : ℂ) by push_cast; ring,
    show (n : ℂ) + 1 = ((n + 1 : ℤ) : ℂ) by push_cast; ring,
    hankelH1_intCast_ofReal_eq_hankelH1Int (n - 1) hx,
    hankelH1_intCast_ofReal_eq_hankelH1Int (n + 1) hx]

/-- Integer-order derivative bridge for `hankelH2` on `(0, ∞)`. -/
theorem deriv_hankelH2_intCast_ofReal_eq_deriv_hankelH2Int (n : ℤ) {x : ℝ} (hx : 0 < x) :
    deriv (hankelH2 (n : ℂ)) (x : ℂ) = deriv (hankelH2Int n) x := by
  rw [(hasDerivAt_hankelH2_div (n : ℂ) (ofReal_mem_slitPlane.mpr hx)).deriv,
    deriv_hankelH2Int_eq_sub_div n hx,
    show (n : ℂ) - 1 = ((n - 1 : ℤ) : ℂ) by push_cast; ring,
    show (n : ℂ) + 1 = ((n + 1 : ℤ) : ℂ) by push_cast; ring,
    hankelH2_intCast_ofReal_eq_hankelH2Int (n - 1) hx,
    hankelH2_intCast_ofReal_eq_hankelH2Int (n + 1) hx]

end Complex

/-! ### Section 2: Large-order Weber–Bessel and Hankel asymptotics -/

namespace Real

/-- Quantitative large-order asymptotic of `Real.besselYInt m x` (`0 < x`):
`Y_m(x) / (-(((m - 1)! / π) * (x / 2)^(-m))) - 1 = O(1 / m)` as `m → ∞`. -/
theorem isBigO_besselYInt_div_factorial_pow_sub_one {x : ℝ} (hx : 0 < x) :
    (fun m : ℕ ↦
        besselYInt m x / (-(((m - 1).factorial : ℝ) / Real.pi) * (x / 2) ^ (-(m : ℤ))) - 1)
      =O[atTop] (fun m : ℕ ↦ (m : ℝ)⁻¹) := by
  set L : ℝ := x / 2
  have hL : 0 < L := half_pos hx
  have hx2L : x = 2 * L := by dsimp [L]; ring
  have hneg_part := isBigO_deriv_order_besselJ_neg_natCast_sub_one hL
  have hpos_log := isBigO_deriv_order_besselJ_natCast_div_add_log hL
  have hlog_o : (fun m : ℕ ↦ -log (m : ℝ)) =O[atTop] (fun m : ℕ ↦ (m : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    rw [norm_neg, Real.norm_of_nonneg (log_nonneg (by exact_mod_cast hm)), Real.norm_natCast,
      one_mul]
    exact (log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hone_o : (fun _ : ℕ ↦ (1 : ℝ)) =O[atTop] (fun m : ℕ ↦ (m : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    rw [norm_one, Real.norm_natCast, one_mul]; exact_mod_cast hm
  have hpos_div_m :
      (fun m : ℕ ↦ deriv (fun κ : ℝ ↦ besselJ κ (2 * L)) (m : ℝ) / (L ^ m / m.factorial))
        =O[atTop] (fun m : ℕ ↦ (m : ℝ)) := by
    simpa using (hpos_log.trans hone_o).add hlog_o
  have htail_m :
      (fun m : ℕ ↦ (L ^ 2) ^ m / ((m.factorial : ℝ) * ((m - 1).factorial : ℝ)))
        =O[atTop] (fun m : ℕ ↦ (m : ℝ)⁻¹ * (m : ℝ)⁻¹) := by
    have ht : Tendsto (fun m : ℕ ↦ L ^ 2 * ((L ^ 2) ^ (m - 1) / ((m - 1).factorial : ℝ)))
        atTop (𝓝 (L ^ 2 * 0)) :=
      (((Real.summable_pow_div_factorial (L ^ 2)).tendsto_atTop_zero).comp
        (tendsto_sub_atTop_nat 1)).const_mul (L ^ 2)
    rw [mul_zero] at ht
    have hprod := ((ht.isBigO_one ℝ).mul isBigO_inv_pred_factorial).mul
      (isBigO_refl (fun m : ℕ ↦ (m : ℝ)⁻¹) atTop)
    refine hprod.congr' ?_ (Eventually.of_forall fun _ ↦ by ring)
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with m hm
    have hm1 : 1 ≤ m := by omega
    have hpow : (L ^ 2) ^ m = L ^ 2 * (L ^ 2) ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ']
    rw [mul_assoc _ (((m - 1).factorial : ℝ)⁻¹),
      show (((m - 1).factorial : ℝ)⁻¹ * (m : ℝ)⁻¹) = ((m.factorial : ℝ)⁻¹) by
        rw [factorial_succ_sub_one_real hm1, mul_inv, mul_comm],
      mul_div_assoc', ← hpow]
    field_simp [(by positivity : ((m - 1).factorial : ℝ) ≠ 0),
      (by positivity : (m.factorial : ℝ) ≠ 0)]
  have hpos_part :
      (fun m : ℕ ↦
          -(deriv (fun κ : ℝ ↦ besselJ κ (2 * L)) (m : ℝ) / (L ^ m / m.factorial)) *
            ((L ^ 2) ^ m / ((m.factorial : ℝ) * ((m - 1).factorial : ℝ))))
        =O[atTop] (fun m : ℕ ↦ (m : ℝ)⁻¹) := by
    refine (hpos_div_m.neg_left.mul htail_m).congr' (Eventually.of_forall fun _ ↦ rfl) ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    field_simp [(by exact_mod_cast (Nat.ne_of_gt hm) : (m : ℝ) ≠ 0)]
  refine (hpos_part.add hneg_part).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with m _
  have hL2m : (L ^ 2) ^ m = L ^ m * L ^ m := by rw [← pow_add, ← two_mul, pow_mul]
  have hzpow : (x / 2) ^ (-(m : ℤ)) = (L ^ m)⁻¹ := by
    change L ^ (-(m : ℤ)) = (L ^ m)⁻¹; rw [zpow_neg, zpow_natCast]
  have hp1 : (-1 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have hsq1 : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hLm : L ^ m ≠ 0 := pow_ne_zero m hL.ne'
  have hfm1 : ((m - 1).factorial : ℝ) ≠ 0 := by positivity
  have hneg_eq :
      deriv (fun κ : ℝ ↦ besselJ κ (2 * L)) (-(m : ℝ)) /
          (-(-1 : ℝ) ^ m * ((m - 1).factorial / L ^ m)) =
        (-1 : ℝ) ^ m * deriv (fun κ : ℝ ↦ besselJ κ (2 * L)) (-(m : ℝ)) /
          (-((m - 1).factorial / L ^ m)) := by
    rw [div_eq_div_iff (mul_ne_zero (neg_ne_zero.mpr hp1) (by positivity))
      (neg_ne_zero.mpr (by positivity))]
    calc deriv (fun κ : ℝ ↦ besselJ κ (2 * L)) (-(m : ℝ)) * -((m - 1).factorial / L ^ m)
        = (-1 : ℝ) * ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) *
            (deriv (fun κ : ℝ ↦ besselJ κ (2 * L)) (-(m : ℝ)) *
              ((m - 1).factorial / L ^ m)) := by
          rw [hsq1]; ring
      _ = (-1 : ℝ) ^ m * deriv (fun κ : ℝ ↦ besselJ κ (2 * L)) (-(m : ℝ)) *
            (-(-1 : ℝ) ^ m * ((m - 1).factorial / L ^ m)) := by ring
  rw [besselYInt_eq_deriv_order_besselJ (m : ℤ) hx]
  simp only [Int.cast_natCast, zpow_natCast]
  rw [show (x / 2) ^ (-(m : ℤ)) = (L ^ m)⁻¹ from hzpow, show x = 2 * L from hx2L, hneg_eq, hL2m]
  field_simp [Real.pi_ne_zero, hLm, hfm1, (by positivity : (m.factorial : ℝ) ≠ 0)]
  ring

/-- **Large-order asymptotic of `Real.besselYInt m x`** (`0 < x`):
`Y_m(x) / (-(((m - 1)! / π) * (x / 2)^(-m))) → 1` as `m → ∞`. -/
theorem tendsto_besselYInt_div_factorial_pow {x : ℝ} (hx : 0 < x) :
    Tendsto
      (fun m : ℕ ↦ besselYInt m x / (-(((m - 1).factorial : ℝ) / Real.pi) * (x / 2) ^ (-(m : ℤ))))
      atTop (𝓝 1) := by
  have h0 := (isBigO_besselYInt_div_factorial_pow_sub_one hx).trans_tendsto
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  simpa using h0.add (tendsto_const_nhds (x := (1 : ℝ)))

/-- Quantitative large-order asymptotic of `deriv (Real.besselYInt m) x` (`0 < x`):
`Y_m'(x) / ((m! / (2 π)) * (x / 2)^(-(m + 1))) - 1 = O(1 / m)` as `m → ∞`. -/
theorem isBigO_deriv_besselYInt_div_factorial_pow_sub_one {x : ℝ} (hx : 0 < x) :
    (fun m : ℕ ↦
        deriv (besselYInt m) x /
          (((m.factorial : ℝ) / (2 * Real.pi)) * (x / 2) ^ (-((m + 1 : ℕ) : ℤ))) - 1)
      =O[atTop] (fun m : ℕ ↦ (m : ℝ)⁻¹) := by
  have h0 := isBigO_besselYInt_div_factorial_pow_sub_one hx
  have h1 : (fun m : ℕ ↦
      besselYInt ((m + 1 : ℕ) : ℤ) x /
        (-(((m.factorial : ℝ) / Real.pi)) * (x / 2) ^ (-((m + 1 : ℕ) : ℤ))) - 1)
      =O[atTop] (fun m : ℕ ↦ (m : ℝ)⁻¹) := by
    have hinv_le : (fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ))⁻¹) =O[atTop] (fun m : ℕ ↦ (m : ℝ)⁻¹) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
      rw [norm_inv, norm_inv, Real.norm_natCast, Real.norm_natCast, one_mul]
      exact inv_anti₀ (by exact_mod_cast hm) (by exact_mod_cast Nat.le_succ m)
    exact ((h0.comp_tendsto (tendsto_add_atTop_nat 1)).trans hinv_le).congr'
      (Eventually.of_forall fun m ↦ by dsimp only [Function.comp_apply]; rw [Nat.add_sub_cancel])
      (Eventually.of_forall fun _ ↦ rfl)
  refine ((h1.const_mul_left 2).sub h0).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  have hzpow : (x / 2) ^ (-((m + 1 : ℕ) : ℤ)) = (2 / x) * (x / 2) ^ (-(m : ℤ)) := by
    rw [show -((m + 1 : ℕ) : ℤ) = (-1 : ℤ) + -(m : ℤ) by omega,
      zpow_add₀ (half_pos hx).ne', zpow_neg_one, inv_div]
  rw [deriv_besselYInt (m : ℤ) hx, show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by omega,
    Int.cast_natCast, hzpow, factorial_succ_sub_one_real hm]
  field_simp [hx.ne', Real.pi_ne_zero, (by exact_mod_cast (Nat.ne_of_gt hm) : (m : ℝ) ≠ 0),
    (by positivity : ((m - 1).factorial : ℝ) ≠ 0), zpow_ne_zero _ (half_pos hx).ne']
  ring

/-- **Large-order asymptotic of `deriv (Real.besselYInt m) x`** (`0 < x`):
`Y_m'(x) / ((m! / (2 π)) * (x / 2)^(-(m + 1))) → 1` as `m → ∞`. -/
theorem tendsto_deriv_besselYInt_div_factorial_pow {x : ℝ} (hx : 0 < x) :
    Tendsto
      (fun m : ℕ ↦
        deriv (besselYInt m) x /
          (((m.factorial : ℝ) / (2 * Real.pi)) * (x / 2) ^ (-((m + 1 : ℕ) : ℤ))))
      atTop (𝓝 1) := by
  have h0 := (isBigO_deriv_besselYInt_div_factorial_pow_sub_one hx).trans_tendsto
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  simpa using h0.add (tendsto_const_nhds (x := (1 : ℝ)))

/-- Quantitative large-order asymptotic of `deriv (Real.besselJ m) x` (`0 < x`):
`J_m'(x) / ((1 / 2) * (x / 2)^(m - 1) / (m - 1)!) - 1 = O(1 / m)` as `m → ∞`. -/
theorem isBigO_deriv_besselJ_natCast_div_pow_div_factorial_sub_one {x : ℝ} (hx : 0 < x) :
    (fun m : ℕ ↦
        deriv (besselJ (m : ℝ)) x / ((1 / 2) * (x / 2) ^ (m - 1) / ((m - 1).factorial : ℝ)) - 1)
      =O[atTop] (fun m : ℕ ↦ (m : ℝ)⁻¹) := by
  set L : ℝ := x / 2
  have hL : 0 < L := half_pos hx
  have hx2L : x = 2 * L := by dsimp [L]; ring
  have hJ := isBigO_besselJ_natCast_div_pow_div_factorial_sub_one hL
  have hJ_tail :
      (fun m : ℕ ↦ 2 * besselJ ((m + 1 : ℕ) : ℝ) x / (L ^ (m - 1) / ((m - 1).factorial : ℝ)))
        =O[atTop] (fun m : ℕ ↦ (m : ℝ)⁻¹) := by
    refine IsBigO.of_bound (2 * L ^ 2) ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have hb := abs_besselJ_int_le_pow_div_factorial ((m + 1 : ℕ) : ℤ) hL.le
    rw [Int.natAbs_natCast, Int.cast_natCast, ← hx2L] at hb
    have hpow : L ^ (m + 1) = L ^ 2 * L ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm]
      ring_nf
    have hfac :
        ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m : ℝ) * ((m - 1).factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, factorial_succ_sub_one_real hm]; ring
    have hm1_ge : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 m
    have hden_pos : 0 < L ^ (m - 1) / ((m - 1).factorial : ℝ) := by positivity
    rw [norm_eq_abs, norm_inv, Real.norm_natCast, abs_div, abs_mul, abs_of_pos two_pos,
      abs_of_pos hden_pos]
    calc 2 * |besselJ ((m + 1 : ℕ) : ℝ) x| / (L ^ (m - 1) / ((m - 1).factorial : ℝ))
        ≤ 2 * (L ^ (m + 1) / ((m + 1).factorial : ℝ)) /
            (L ^ (m - 1) / ((m - 1).factorial : ℝ)) := by gcongr
      _ = 2 * L ^ 2 / (((m + 1 : ℕ) : ℝ) * (m : ℝ)) := by
          rw [hpow, hfac]
          field_simp [pow_ne_zero (m - 1) hL.ne', (by positivity : ((m - 1).factorial : ℝ) ≠ 0)]
      _ ≤ 2 * L ^ 2 / (1 * (m : ℝ)) := by gcongr
      _ = 2 * L ^ 2 * (m : ℝ)⁻¹ := by ring
  refine (hJ.sub hJ_tail).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  have hpow : L ^ m = L * L ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
  rw [deriv_besselJ (m : ℝ) hx, show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring, ← hx2L]
  change (besselJ (m : ℝ) x / (L ^ m / (m.factorial : ℝ)) - 1) -
      2 * besselJ ((m + 1 : ℕ) : ℝ) x / (L ^ (m - 1) / ((m - 1).factorial : ℝ)) =
    ((m : ℝ) / x * besselJ (m : ℝ) x - besselJ ((m + 1 : ℕ) : ℝ) x) /
      (1 / 2 * L ^ (m - 1) / ((m - 1).factorial : ℝ)) - 1
  rw [hx2L, hpow, factorial_succ_sub_one_real hm]
  field_simp [hL.ne', (by exact_mod_cast (Nat.ne_of_gt hm) : (m : ℝ) ≠ 0),
    pow_ne_zero (m - 1) hL.ne', (by positivity : ((m - 1).factorial : ℝ) ≠ 0)]
  ring_nf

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

end Real

namespace Complex

/-- Quantitative large-order asymptotic of `Complex.hankelH2Int m x` (`0 < x`):
`H_m^{(2)}(x) / (i ((m - 1)! / π) (x / 2)^(-m)) - 1 = O(1 / m)` as `m → ∞`. -/
theorem isBigO_hankelH2Int_div_factorial_pow_sub_one {x : ℝ} (hx : 0 < x) :
    (fun m : ℕ ↦
        hankelH2Int m x /
          (I * ((((m - 1).factorial : ℝ) / Real.pi : ℝ) : ℂ) * ((x / 2 : ℝ) : ℂ) ^ (-(m : ℤ))) - 1)
      =O[atTop] (fun m : ℕ ↦ (m : ℝ)⁻¹) := by
  have hY : (fun m : ℕ ↦
      ((Real.besselYInt m x /
        (-(((m - 1).factorial : ℝ) / Real.pi) * (x / 2) ^ (-(m : ℤ))) - 1 : ℝ) : ℂ))
      =O[atTop] (fun m : ℕ ↦ (m : ℝ)⁻¹) :=
    ofReal_isBigO (Real.isBigO_besselYInt_div_factorial_pow_sub_one hx)
  have hJ : (fun m : ℕ ↦
      (Real.besselJ m x : ℂ) /
        (I * ((((m - 1).factorial : ℝ) / Real.pi : ℝ) : ℂ) * ((x / 2 : ℝ) : ℂ) ^ (-(m : ℤ))))
      =O[atTop] (fun m : ℕ ↦ (m : ℝ)⁻¹) := by
    refine (IsBigO.of_bound Real.pi ?_).trans (isBigO_pow_div_factorial_sq (x / 2))
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m _
    have hL : 0 < x / 2 := half_pos hx
    have hb := Real.abs_besselJ_int_le_pow_div_factorial (m : ℤ) hL.le
    rw [Int.natAbs_natCast, Int.cast_natCast, show 2 * (x / 2) = x by ring] at hb
    rw [norm_div, norm_mul, norm_mul, norm_I, one_mul, ← ofReal_zpow, Complex.norm_real,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ((m - 1).factorial : ℝ) / Real.pi),
      Real.norm_of_nonneg (zpow_pos hL _).le, zpow_neg, zpow_natCast,
      Real.norm_of_nonneg (by positivity)]
    have hpow2 : (x / 2) ^ m * (x / 2) ^ m = ((x / 2) ^ 2) ^ m := by
      rw [← pow_add, ← two_mul, pow_mul]
    calc |Real.besselJ (m : ℝ) x| / (((m - 1).factorial : ℝ) / Real.pi * ((x / 2) ^ m)⁻¹)
        ≤ ((x / 2) ^ m / (m.factorial : ℝ)) /
            (((m - 1).factorial : ℝ) / Real.pi * ((x / 2) ^ m)⁻¹) := by gcongr
      _ = Real.pi * (((x / 2) ^ 2) ^ m / ((m.factorial : ℝ) * ((m - 1).factorial : ℝ))) := by
          rw [← hpow2]
          field_simp [Real.pi_ne_zero, pow_ne_zero m hL.ne',
            (by positivity : ((m - 1).factorial : ℝ) ≠ 0), (by positivity : (m.factorial : ℝ) ≠ 0)]
  refine (hJ.add hY).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m _
  rw [hankelH2Int_def, Int.cast_natCast, ← ofReal_zpow]
  set A : ℝ := ((m - 1).factorial : ℝ) / Real.pi
  set B : ℝ := (x / 2) ^ (-(m : ℤ))
  have hA : (A : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by dsimp [A]; positivity)
  have hB : (B : ℂ) ≠ 0 := ofReal_ne_zero.mpr (zpow_ne_zero _ (half_pos hx).ne')
  push_cast; field_simp [I_ne_zero, hA, hB]; ring

/-- **Large-order asymptotic of `Complex.hankelH2Int m x`** (`0 < x`):
`H_m^{(2)}(x) / (i ((m - 1)! / π) (x / 2)^(-m)) → 1` as `m → ∞`. -/
theorem tendsto_hankelH2Int_div_factorial_pow {x : ℝ} (hx : 0 < x) :
    Tendsto
      (fun m : ℕ ↦
        hankelH2Int m x /
          (I * ((((m - 1).factorial : ℝ) / Real.pi : ℝ) : ℂ) * ((x / 2 : ℝ) : ℂ) ^ (-(m : ℤ))))
      atTop (𝓝 1) := by
  have h0 := (isBigO_hankelH2Int_div_factorial_pow_sub_one hx).trans_tendsto
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  simpa using h0.add (tendsto_const_nhds (x := (1 : ℂ)))

/-- Quantitative large-order asymptotic of `deriv (Complex.hankelH2Int m) x` (`0 < x`):
`(H_m^{(2)})'(x) / (-i (m! / (2 π)) (x / 2)^(-(m + 1))) - 1 = O(1 / m)` as `m → ∞`. -/
theorem isBigO_deriv_hankelH2Int_div_factorial_pow_sub_one {x : ℝ} (hx : 0 < x) :
    (fun m : ℕ ↦
        deriv (hankelH2Int m) x /
          (-I * (((m.factorial : ℝ) / (2 * Real.pi) : ℝ) : ℂ) *
            ((x / 2 : ℝ) : ℂ) ^ (-((m + 1 : ℕ) : ℤ))) - 1)
      =O[atTop] (fun m : ℕ ↦ (m : ℝ)⁻¹) := by
  have hY : (fun m : ℕ ↦
      ((deriv (Real.besselYInt m) x /
        (((m.factorial : ℝ) / (2 * Real.pi)) * (x / 2) ^ (-((m + 1 : ℕ) : ℤ))) - 1 : ℝ) : ℂ))
      =O[atTop] (fun m : ℕ ↦ (m : ℝ)⁻¹) :=
    ofReal_isBigO (Real.isBigO_deriv_besselYInt_div_factorial_pow_sub_one hx)
  have hJ : (fun m : ℕ ↦
      ((deriv (Real.besselJ (m : ℝ)) x : ℝ) : ℂ) /
        (-I * (((m.factorial : ℝ) / (2 * Real.pi) : ℝ) : ℂ) *
          ((x / 2 : ℝ) : ℂ) ^ (-((m + 1 : ℕ) : ℤ))))
      =O[atTop] (fun m : ℕ ↦ (m : ℝ)⁻¹) := by
    refine (IsBigO.of_bound (2 * Real.pi * (1 / 2 + (x / 2) ^ 2)) ?_).trans
      (isBigO_pow_div_factorial_sq (x / 2))
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have hL : 0 < x / 2 := half_pos hx
    have hb := Real.abs_deriv_besselJ_natCast_le hx hm
    rw [norm_div, norm_mul, norm_mul, norm_neg, norm_I, one_mul, ← ofReal_zpow, Complex.norm_real,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (m.factorial : ℝ) / (2 * Real.pi)),
      Real.norm_of_nonneg (zpow_pos hL _).le, zpow_neg, zpow_natCast,
      Real.norm_of_nonneg (by positivity)]
    have hpow : (x / 2) ^ (m - 1) * (x / 2) ^ (m + 1) = ((x / 2) ^ 2) ^ m := by
      rw [← pow_add, show m - 1 + (m + 1) = 2 * m by omega, pow_mul]
    calc |deriv (Real.besselJ (m : ℝ)) x| /
          ((m.factorial : ℝ) / (2 * Real.pi) * ((x / 2) ^ (m + 1))⁻¹)
        ≤ ((1 / 2 + (x / 2) ^ 2) * ((x / 2) ^ (m - 1) / ((m - 1).factorial : ℝ))) /
            ((m.factorial : ℝ) / (2 * Real.pi) * ((x / 2) ^ (m + 1))⁻¹) := by gcongr
      _ = 2 * Real.pi * (1 / 2 + (x / 2) ^ 2) *
            (((x / 2) ^ 2) ^ m / ((m.factorial : ℝ) * ((m - 1).factorial : ℝ))) := by
          rw [← hpow]
          field_simp [Real.pi_ne_zero, pow_ne_zero (m + 1) hL.ne',
            (by positivity : ((m - 1).factorial : ℝ) ≠ 0), (by positivity : (m.factorial : ℝ) ≠ 0)]
  refine (hJ.add hY).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m _
  rw [deriv_hankelH2Int_eq_sub (m : ℤ) hx, Int.cast_natCast, ← ofReal_zpow]
  set A : ℝ := (m.factorial : ℝ) / (2 * Real.pi)
  set B : ℝ := (x / 2) ^ (-((m + 1 : ℕ) : ℤ))
  have hA : (A : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by dsimp [A]; positivity)
  have hB : (B : ℂ) ≠ 0 := ofReal_ne_zero.mpr (zpow_ne_zero _ (half_pos hx).ne')
  push_cast; field_simp [I_ne_zero, hA, hB]; ring

/-- **Large-order asymptotic of `deriv (Complex.hankelH2Int m) x`** (`0 < x`):
`(H_m^{(2)})'(x) / (-i (m! / (2 π)) (x / 2)^(-(m + 1))) → 1` as `m → ∞`. -/
theorem tendsto_deriv_hankelH2Int_div_factorial_pow {x : ℝ} (hx : 0 < x) :
    Tendsto
      (fun m : ℕ ↦
        deriv (hankelH2Int m) x /
          (-I * (((m.factorial : ℝ) / (2 * Real.pi) : ℝ) : ℂ) *
            ((x / 2 : ℝ) : ℂ) ^ (-((m + 1 : ℕ) : ℤ))))
      atTop (𝓝 1) := by
  have h0 := (isBigO_deriv_hankelH2Int_div_factorial_pow_sub_one hx).trans_tendsto
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  simpa using h0.add (tendsto_const_nhds (x := (1 : ℂ)))

/-! ### Section 3: Annular Robin-ratio exponential decay -/

private lemma isBigO_linearComb_besselJ_deriv {x : ℝ} (hx : 0 < x) (a b : ℂ) :
    (fun m : ℕ ↦
        a * (Real.besselJ m x : ℂ) + b * ((deriv (Real.besselJ (m : ℝ)) x : ℝ) : ℂ))
      =O[atTop] (fun m : ℕ ↦ (x / 2) ^ (m - 1) / ((m - 1).factorial : ℝ)) := by
  refine IsBigO.of_bound (‖a‖ * (x / 2) + ‖b‖ * (1 / 2 + (x / 2) ^ 2)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  have hL : 0 < x / 2 := half_pos hx
  have hbJ := Real.abs_besselJ_int_le_pow_div_factorial (m : ℤ) hL.le
  rw [Int.natAbs_natCast, Int.cast_natCast, show 2 * (x / 2) = x by ring] at hbJ
  have hJ_le : |Real.besselJ (m : ℝ) x| ≤
      (x / 2) * ((x / 2) ^ (m - 1) / ((m - 1).factorial : ℝ)) := by
    have hpow : (x / 2) ^ m = (x / 2) * (x / 2) ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
    have hfac : ((m - 1).factorial : ℝ) ≤ (m.factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (by omega))
    calc |Real.besselJ (m : ℝ) x| ≤ (x / 2) ^ m / (m.factorial : ℝ) := hbJ
      _ ≤ (x / 2) ^ m / ((m - 1).factorial : ℝ) := by gcongr
      _ = (x / 2) * ((x / 2) ^ (m - 1) / ((m - 1).factorial : ℝ)) := by rw [hpow]; ring
  have hdJ := Real.abs_deriv_besselJ_natCast_le hx hm
  rw [Real.norm_of_nonneg (by positivity)]
  calc ‖a * (Real.besselJ m x : ℂ) + b * ((deriv (Real.besselJ (m : ℝ)) x : ℝ) : ℂ)‖
      ≤ ‖a * (Real.besselJ m x : ℂ)‖ + ‖b * ((deriv (Real.besselJ (m : ℝ)) x : ℝ) : ℂ)‖ :=
        norm_add_le _ _
    _ = ‖a‖ * |Real.besselJ (m : ℝ) x| + ‖b‖ * |deriv (Real.besselJ (m : ℝ)) x| := by
        simp [Complex.norm_real]
    _ ≤ ‖a‖ * ((x / 2) * ((x / 2) ^ (m - 1) / ((m - 1).factorial : ℝ))) +
          ‖b‖ * ((1 / 2 + (x / 2) ^ 2) * ((x / 2) ^ (m - 1) / ((m - 1).factorial : ℝ))) := by
        gcongr
    _ = (‖a‖ * (x / 2) + ‖b‖ * (1 / 2 + (x / 2) ^ 2)) *
          ((x / 2) ^ (m - 1) / ((m - 1).factorial : ℝ)) := by ring

private lemma isBigO_hankelH2Int_sq {x : ℝ} (hx : 0 < x) :
    (fun m : ℕ ↦ (hankelH2Int m x) ^ 2) =O[atTop]
      (fun m : ℕ ↦ (((m - 1).factorial : ℝ) * (x / 2) ^ (-(m : ℤ))) ^ 2) := by
  have ht := (tendsto_hankelH2Int_div_factorial_pow hx).norm
  rw [norm_one] at ht
  refine IsBigO.of_bound (4 / Real.pi ^ 2) ?_
  filter_upwards [ht.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))] with m hm
  have hL : 0 < x / 2 := half_pos hx
  set D : ℝ := ((m - 1).factorial : ℝ) / Real.pi * (x / 2) ^ (-(m : ℤ))
  have hD_pos : 0 < D := mul_pos (by positivity) (zpow_pos hL _)
  have hnorm_den :
      ‖I * ((((m - 1).factorial : ℝ) / Real.pi : ℝ) : ℂ) *
          ((x / 2 : ℝ) : ℂ) ^ (-(m : ℤ))‖ = D := by
    rw [norm_mul, norm_mul, norm_I, one_mul, ← ofReal_zpow, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (zpow_pos hL _).le]
  rw [norm_div, hnorm_den] at hm
  rw [norm_pow, Real.norm_of_nonneg (sq_nonneg _)]
  calc ‖hankelH2Int m x‖ ^ 2 ≤ (2 * D) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((div_lt_iff₀ hD_pos).mp hm).le 2
    _ = 4 / Real.pi ^ 2 * (((m - 1).factorial : ℝ) * (x / 2) ^ (-(m : ℤ))) ^ 2 := by
        dsimp only [D]; ring

private lemma isBigO_deriv_hankelH2Int_sq {x : ℝ} (hx : 0 < x) :
    (fun m : ℕ ↦ (deriv (hankelH2Int m) x) ^ 2) =O[atTop]
      (fun m : ℕ ↦ ((m.factorial : ℝ) * (x / 2) ^ (-((m + 1 : ℕ) : ℤ))) ^ 2) := by
  have ht := (tendsto_deriv_hankelH2Int_div_factorial_pow hx).norm
  rw [norm_one] at ht
  refine IsBigO.of_bound (1 / Real.pi ^ 2) ?_
  filter_upwards [ht.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))] with m hm
  have hL : 0 < x / 2 := half_pos hx
  set D : ℝ := (m.factorial : ℝ) / (2 * Real.pi) * (x / 2) ^ (-((m + 1 : ℕ) : ℤ))
  have hD_pos : 0 < D := mul_pos (by positivity) (zpow_pos hL _)
  have hnorm_den :
      ‖-I * (((m.factorial : ℝ) / (2 * Real.pi) : ℝ) : ℂ) *
          ((x / 2 : ℝ) : ℂ) ^ (-((m + 1 : ℕ) : ℤ))‖ = D := by
    rw [norm_mul, norm_mul, norm_neg, norm_I, one_mul, ← ofReal_zpow, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (zpow_pos hL _).le]
  rw [norm_div, hnorm_den] at hm
  rw [norm_pow, Real.norm_of_nonneg (sq_nonneg _)]
  calc ‖deriv (hankelH2Int m) x‖ ^ 2 ≤ (2 * D) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((div_lt_iff₀ hD_pos).mp hm).le 2
    _ = 1 / Real.pi ^ 2 * ((m.factorial : ℝ) * (x / 2) ^ (-((m + 1 : ℕ) : ℤ))) ^ 2 := by
        dsimp only [D]; field_simp [Real.pi_ne_zero]

private lemma isBigO_inv_linearComb_hankelH2Int_deriv {x : ℝ} (hx : 0 < x)
    (c : ℂ) {d : ℂ} (hd : d ≠ 0) :
    (fun m : ℕ ↦ (c * hankelH2Int m x + d * deriv (hankelH2Int m) x)⁻¹) =O[atTop]
      (fun m : ℕ ↦ ((m.factorial : ℝ) * (x / 2) ^ (-((m + 1 : ℕ) : ℤ)))⁻¹) := by
  have h1 := tendsto_hankelH2Int_div_factorial_pow hx
  have h2 := tendsto_deriv_hankelH2Int_div_factorial_pow hx
  have hrat0 : Tendsto (fun m : ℕ ↦ -(c / d) * (((x : ℂ)) * ((m : ℂ))⁻¹)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ)⁻¹ : ℂ)) atTop (𝓝 0) := by
      have ht := (continuous_ofReal.tendsto 0).comp
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      simpa [Function.comp_def] using ht
    simpa using ((hinv.const_mul (x : ℂ)).const_mul (-(c / d)))
  have hlim : Tendsto (fun m : ℕ ↦
      (c * hankelH2Int m x + d * deriv (hankelH2Int m) x) /
        (d * (-I * (((m.factorial : ℝ) / (2 * Real.pi) : ℝ) : ℂ) *
          ((x / 2 : ℝ) : ℂ) ^ (-((m + 1 : ℕ) : ℤ))))) atTop (𝓝 1) := by
    have hsum := (hrat0.mul h1).add h2
    rw [zero_mul, zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have hmc : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by exact_mod_cast (Nat.ne_of_gt hm))
    have hzpow : (x / 2) ^ (-((m + 1 : ℕ) : ℤ)) = (2 / x) * (x / 2) ^ (-(m : ℤ)) := by
      rw [show -((m + 1 : ℕ) : ℤ) = (-1 : ℤ) + -(m : ℤ) by omega,
        zpow_add₀ (half_pos hx).ne', zpow_neg_one, inv_div]
    rw [← ofReal_zpow, ← ofReal_zpow, hzpow, factorial_succ_sub_one_real hm]
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
    have hfm1 : (((m - 1).factorial : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
    have hzp : (((x / 2) ^ (-(m : ℤ)) : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (zpow_ne_zero _ (half_pos hx).ne')
    push_cast; field_simp [hd, I_ne_zero, hpi, hxc, hmc, hfm1, hzp]; ring
  have hnorm_lim := hlim.norm
  rw [norm_one] at hnorm_lim
  refine IsBigO.of_bound (4 * Real.pi / ‖d‖) ?_
  filter_upwards [hnorm_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with m hm
  have hL : 0 < x / 2 := half_pos hx
  set D : ℝ := ‖d‖ * ((m.factorial : ℝ) / (2 * Real.pi) * (x / 2) ^ (-((m + 1 : ℕ) : ℤ)))
  have hD_pos : 0 < D := mul_pos (norm_pos_iff.mpr hd) (mul_pos (by positivity) (zpow_pos hL _))
  have hden :
      ‖d * (-I * (((m.factorial : ℝ) / (2 * Real.pi) : ℝ) : ℂ) *
          ((x / 2 : ℝ) : ℂ) ^ (-((m + 1 : ℕ) : ℤ)))‖ = D := by
    rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_I, one_mul, ← ofReal_zpow, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (zpow_pos hL _).le]
  rw [norm_div, hden] at hm
  have hlow : (1 / 2) * D < ‖c * hankelH2Int m x + d * deriv (hankelH2Int m) x‖ :=
    (lt_div_iff₀ hD_pos).mp hm
  rw [norm_inv, norm_inv, Real.norm_of_nonneg (by positivity)]
  calc ‖c * hankelH2Int m x + d * deriv (hankelH2Int m) x‖⁻¹
      ≤ ((1 / 2) * D)⁻¹ := inv_anti₀ (by positivity) hlow.le
    _ = 4 * Real.pi / ‖d‖ * ((m.factorial : ℝ) * (x / 2) ^ (-((m + 1 : ℕ) : ℤ)))⁻¹ := by
        dsimp only [D]; field_simp [(norm_pos_iff.mpr hd).ne', Real.pi_ne_zero]; ring

private lemma robin_zpow_ratio_sq {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    {m : ℕ} (hm : 1 ≤ m) :
    (x₁ / 2) ^ (m - 1) / (x₁ / 2) ^ (-((m + 1 : ℕ) : ℤ)) * ((x₂ / 2) ^ (-(m : ℤ))) ^ 2 =
      (x₁ / x₂) ^ (2 * m) := by
  have hx1_ne : (x₁ / 2) ≠ 0 := (half_pos hx₁).ne'
  have hx2_ne : (x₂ / 2) ≠ 0 := (half_pos hx₂).ne'
  rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, div_inv_eq_mul, ← pow_add,
    show m - 1 + (m + 1) = 2 * m by omega, inv_pow, ← pow_mul, mul_comm m 2,
    ← div_eq_mul_inv, ← div_pow]
  congr 1
  field_simp [two_ne_zero]

/-- **Annular Robin-ratio exponential decay (value-squared form)**: for `0 < x₁ < x₂`, `0 < η`,
and any `η_sh : ℂ`,
`((η J_n(x₁) + i η_sh J_n'(x₁)) / (η H_n^{(2)}(x₁) + i η_sh (H_n^{(2)})'(x₁))) (H_n^{(2)}(x₂))^2 =
O((x₁ / x₂)^(2 |n|))` along `Filter.cofinite`. -/
theorem isBigO_robin_besselJ_div_hankelH2Int_mul_sq {x₁ x₂ : ℝ} (hx₁ : 0 < x₁)
    (hx₁₂ : x₁ < x₂) {η : ℝ} (hη : 0 < η) (η_sh : ℂ) :
    (fun n : ℤ ↦
        (((η : ℂ) * (Real.besselJ n x₁ : ℂ) +
            I * η_sh * ((deriv (Real.besselJ (n : ℝ)) x₁ : ℝ) : ℂ)) /
          ((η : ℂ) * hankelH2Int n x₁ + I * η_sh * deriv (hankelH2Int n) x₁)) *
          (hankelH2Int n x₂) ^ 2)
      =O[cofinite] (fun n : ℤ ↦ (x₁ / x₂) ^ (2 * n.natAbs)) := by
  have hx₂ : 0 < x₂ := hx₁.trans hx₁₂
  have hL₁ : 0 < x₁ / 2 := half_pos hx₁
  have hnat :
      (fun m : ℕ ↦
          (((η : ℂ) * (Real.besselJ m x₁ : ℂ) +
              I * η_sh * ((deriv (Real.besselJ (m : ℝ)) x₁ : ℝ) : ℂ)) /
            ((η : ℂ) * hankelH2Int m x₁ + I * η_sh * deriv (hankelH2Int m) x₁)) *
            (hankelH2Int m x₂) ^ 2)
        =O[atTop] (fun m : ℕ ↦ (x₁ / x₂) ^ (2 * m)) := by
    rcases eq_or_ne η_sh 0 with rfl | hη_sh
    · have hJ : (fun m : ℕ ↦ (η : ℂ) * (Real.besselJ m x₁ : ℂ)) =O[atTop]
          (fun m : ℕ ↦ (x₁ / 2) ^ m / (m.factorial : ℝ)) :=
        IsBigO.of_bound η (Eventually.of_forall fun m ↦ by
          have hbJ := Real.abs_besselJ_int_le_pow_div_factorial (m : ℤ) hL₁.le
          rw [Int.natAbs_natCast, Int.cast_natCast, show 2 * (x₁ / 2) = x₁ by ring] at hbJ
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hη.le,
            Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left hbJ hη.le)
      have hden : (fun m : ℕ ↦ ((η : ℂ) * hankelH2Int m x₁)⁻¹) =O[atTop]
          (fun m : ℕ ↦ (((m - 1).factorial : ℝ) * (x₁ / 2) ^ (-(m : ℤ)))⁻¹) := by
        have ht := (tendsto_hankelH2Int_div_factorial_pow hx₁).norm
        rw [norm_one] at ht
        refine IsBigO.of_bound (2 * Real.pi / η) ?_
        filter_upwards [ht.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with m hm
        set D : ℝ := ((m - 1).factorial : ℝ) / Real.pi * (x₁ / 2) ^ (-(m : ℤ))
        have hD_pos : 0 < D := mul_pos (by positivity) (zpow_pos hL₁ _)
        have hnorm_den :
            ‖I * ((((m - 1).factorial : ℝ) / Real.pi : ℝ) : ℂ) *
                ((x₁ / 2 : ℝ) : ℂ) ^ (-(m : ℤ))‖ = D := by
          rw [norm_mul, norm_mul, norm_I, one_mul, ← ofReal_zpow, Complex.norm_real,
            Complex.norm_real, Real.norm_of_nonneg (by positivity),
            Real.norm_of_nonneg (zpow_pos hL₁ _).le]
        rw [norm_div, hnorm_den] at hm
        have hlow : (1 / 2) * D < ‖hankelH2Int m x₁‖ := (lt_div_iff₀ hD_pos).mp hm
        rw [norm_inv, norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hη.le,
          Real.norm_of_nonneg (by positivity)]
        calc (η * ‖hankelH2Int m x₁‖)⁻¹ ≤ (η * ((1 / 2) * D))⁻¹ :=
              inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hlow.le hη.le)
          _ = 2 * Real.pi / η * (((m - 1).factorial : ℝ) * (x₁ / 2) ^ (-(m : ℤ)))⁻¹ := by
              dsimp only [D]; field_simp [hη.ne', Real.pi_ne_zero]
      refine (((hJ.mul hden).mul (isBigO_hankelH2Int_sq hx₂)).trans (IsBigO.of_bound 1 ?_)).congr'
        (Eventually.of_forall fun _ ↦ by simp [div_eq_mul_inv]) (Eventually.of_forall fun _ ↦ rfl)
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
      have hfac_le : ((m - 1).factorial : ℝ) ≤ (m.factorial : ℝ) :=
        Nat.cast_le.mpr (Nat.factorial_le (by omega))
      have hpow_eq :
          (x₁ / 2) ^ m / (m.factorial : ℝ) *
              (((m - 1).factorial : ℝ) * (x₁ / 2) ^ (-(m : ℤ)))⁻¹ *
              (((m - 1).factorial : ℝ) * (x₂ / 2) ^ (-(m : ℤ))) ^ 2 =
            (((m - 1).factorial : ℝ) / (m.factorial : ℝ)) * (x₁ / x₂) ^ (2 * m) := by
        have h1 : (x₁ / 2) ^ m / (x₁ / 2) ^ (-(m : ℤ)) * ((x₂ / 2) ^ (-(m : ℤ))) ^ 2 =
            (x₁ / x₂) ^ (2 * m) := by
          rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, div_inv_eq_mul, ← pow_add, ← two_mul,
            inv_pow, ← pow_mul, mul_comm m 2, ← div_eq_mul_inv, ← div_pow]
          congr 1
          field_simp [two_ne_zero]
        rw [← h1]
        field_simp [zpow_ne_zero _ hL₁.ne', (by positivity : ((m - 1).factorial : ℝ) ≠ 0),
          (by positivity : (m.factorial : ℝ) ≠ 0)]
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul,
        hpow_eq]
      exact mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ hfac_le (by positivity))
    · have hnum := isBigO_linearComb_besselJ_deriv hx₁ (η : ℂ) (I * η_sh)
      have hden := isBigO_inv_linearComb_hankelH2Int_deriv hx₁ (η : ℂ)
        (mul_ne_zero I_ne_zero hη_sh)
      refine (((hnum.mul hden).mul (isBigO_hankelH2Int_sq hx₂)).trans
        (IsBigO.of_bound 1 ?_)).congr'
        (Eventually.of_forall fun _ ↦ by simp only [div_eq_mul_inv, mul_assoc])
        (Eventually.of_forall fun _ ↦ rfl)
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
      have hfac_le : ((m - 1).factorial : ℝ) ≤ (m.factorial : ℝ) :=
        Nat.cast_le.mpr (Nat.factorial_le (by omega))
      have hpow_eq :
          (x₁ / 2) ^ (m - 1) / ((m - 1).factorial : ℝ) *
              ((m.factorial : ℝ) * (x₁ / 2) ^ (-((m + 1 : ℕ) : ℤ)))⁻¹ *
              (((m - 1).factorial : ℝ) * (x₂ / 2) ^ (-(m : ℤ))) ^ 2 =
            (((m - 1).factorial : ℝ) / (m.factorial : ℝ)) * (x₁ / x₂) ^ (2 * m) := by
        rw [← robin_zpow_ratio_sq hx₁ hx₂ hm]
        field_simp [zpow_ne_zero _ hL₁.ne', (by positivity : ((m - 1).factorial : ℝ) ≠ 0),
          (by positivity : (m.factorial : ℝ) ≠ 0)]
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul,
        hpow_eq]
      exact mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ hfac_le (by positivity))
  refine (hnat.comp_tendsto tendsto_natAbs_cofinite).congr'
    (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only [Function.comp_apply]
  rw [besselJ_eq_intParitySign_mul_natAbs n x₁, deriv_besselJ_eq_intParitySign_mul_natAbs n x₁,
    hankelH2Int_eq_intParitySign_mul_natAbs n x₁,
    deriv_hankelH2Int_eq_intParitySign_mul_natAbs n hx₁,
    hankelH2Int_eq_intParitySign_mul_natAbs n x₂]
  have hs0 : (intParitySign n : ℂ) ≠ 0 := ofReal_ne_zero.mpr (intParitySign_ne_zero n)
  have hsq : (intParitySign n : ℂ) ^ 2 = 1 := by
    rw [sq, ← ofReal_mul, intParitySign_sq, ofReal_one]
  simp only [ofReal_mul]
  rw [show (η : ℂ) * ((intParitySign n : ℂ) * (Real.besselJ (n.natAbs : ℝ) x₁ : ℂ)) +
      I * η_sh * ((intParitySign n : ℂ) * ((deriv (Real.besselJ (n.natAbs : ℝ)) x₁ : ℝ) : ℂ)) =
      (intParitySign n : ℂ) * ((η : ℂ) * (Real.besselJ (n.natAbs : ℝ) x₁ : ℂ) +
        I * η_sh * ((deriv (Real.besselJ (n.natAbs : ℝ)) x₁ : ℝ) : ℂ)) by ring,
    show (η : ℂ) * ((intParitySign n : ℂ) * hankelH2Int n.natAbs x₁) +
      I * η_sh * ((intParitySign n : ℂ) * deriv (hankelH2Int n.natAbs) x₁) =
      (intParitySign n : ℂ) * ((η : ℂ) * hankelH2Int n.natAbs x₁ +
        I * η_sh * deriv (hankelH2Int n.natAbs) x₁) by ring,
    mul_div_mul_left _ _ hs0, mul_pow, hsq, one_mul]

/-- **Annular Robin-ratio exponential decay (derivative-squared form)**: for `0 < x₁ < x₂`,
`0 < η`, and any `η_sh : ℂ`,
`((η J_n'(x₁) - i η_sh J_n(x₁)) / (η (H_n^{(2)})'(x₁) - i η_sh H_n^{(2)}(x₁))) *`
`((H_n^{(2)})'(x₂))^2 = O((1 + |n|)^2 (x₁ / x₂)^(2 |n|))` along `Filter.cofinite`. -/
theorem isBigO_robin_deriv_besselJ_div_hankelH2Int_mul_deriv_sq {x₁ x₂ : ℝ} (hx₁ : 0 < x₁)
    (hx₁₂ : x₁ < x₂) {η : ℝ} (hη : 0 < η) (η_sh : ℂ) :
    (fun n : ℤ ↦
        (((η : ℂ) * ((deriv (Real.besselJ (n : ℝ)) x₁ : ℝ) : ℂ) -
            I * η_sh * (Real.besselJ n x₁ : ℂ)) /
          ((η : ℂ) * deriv (hankelH2Int n) x₁ - I * η_sh * hankelH2Int n x₁)) *
          (deriv (hankelH2Int n) x₂) ^ 2)
      =O[cofinite] (fun n : ℤ ↦ (1 + |(n : ℝ)|) ^ (2 : ℝ) * (x₁ / x₂) ^ (2 * n.natAbs)) := by
  have hx₂ : 0 < x₂ := hx₁.trans hx₁₂
  have hL₁ : 0 < x₁ / 2 := half_pos hx₁
  have hnat :
      (fun m : ℕ ↦
          (((η : ℂ) * ((deriv (Real.besselJ (m : ℝ)) x₁ : ℝ) : ℂ) -
              I * η_sh * (Real.besselJ m x₁ : ℂ)) /
            ((η : ℂ) * deriv (hankelH2Int m) x₁ - I * η_sh * hankelH2Int m x₁)) *
            (deriv (hankelH2Int m) x₂) ^ 2)
        =O[atTop] (fun m : ℕ ↦ (1 + (m : ℝ)) ^ (2 : ℝ) * (x₁ / x₂) ^ (2 * m)) := by
    have hnum : (fun m : ℕ ↦
        (η : ℂ) * ((deriv (Real.besselJ (m : ℝ)) x₁ : ℝ) : ℂ) -
          I * η_sh * (Real.besselJ m x₁ : ℂ)) =O[atTop]
        (fun m : ℕ ↦ (x₁ / 2) ^ (m - 1) / ((m - 1).factorial : ℝ)) :=
      (isBigO_linearComb_besselJ_deriv hx₁ (-(I * η_sh)) (η : ℂ)).congr_left fun m ↦ by ring
    have hden : (fun m : ℕ ↦
        ((η : ℂ) * deriv (hankelH2Int m) x₁ - I * η_sh * hankelH2Int m x₁)⁻¹) =O[atTop]
        (fun m : ℕ ↦ ((m.factorial : ℝ) * (x₁ / 2) ^ (-((m + 1 : ℕ) : ℤ)))⁻¹) :=
      (isBigO_inv_linearComb_hankelH2Int_deriv hx₁ (-(I * η_sh))
        (ofReal_ne_zero.mpr hη.ne')).congr_left fun m ↦ by ring
    refine (((hnum.mul hden).mul (isBigO_deriv_hankelH2Int_sq hx₂)).trans
      (IsBigO.of_bound (1 / (x₂ / 2) ^ 2) ?_)).congr'
      (Eventually.of_forall fun _ ↦ by simp only [div_eq_mul_inv])
      (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have hpow_eq :
        (x₁ / 2) ^ (m - 1) / ((m - 1).factorial : ℝ) *
            ((m.factorial : ℝ) * (x₁ / 2) ^ (-((m + 1 : ℕ) : ℤ)))⁻¹ *
            ((m.factorial : ℝ) * (x₂ / 2) ^ (-((m + 1 : ℕ) : ℤ))) ^ 2 =
          (1 / (x₂ / 2) ^ 2) * ((m : ℝ) * (x₁ / x₂) ^ (2 * m)) := by
      have h1 : (x₂ / 2) ^ (-((m + 1 : ℕ) : ℤ)) = (x₂ / 2)⁻¹ * (x₂ / 2) ^ (-(m : ℤ)) := by
        rw [show (-((m + 1 : ℕ) : ℤ)) = (-1 : ℤ) + -(m : ℤ) by omega,
          zpow_add₀ (half_pos hx₂).ne', zpow_neg_one]
      rw [← robin_zpow_ratio_sq hx₁ hx₂ hm, factorial_succ_sub_one_real hm, h1]
      field_simp [zpow_ne_zero _ hL₁.ne', (by positivity : ((m - 1).factorial : ℝ) ≠ 0),
        (by positivity : (m : ℝ) ≠ 0), (half_pos hx₂).ne']
    have hm_le_sq : (m : ℝ) ≤ (1 + (m : ℝ)) ^ (2 : ℝ) := by
      rw [Real.rpow_two]; nlinarith [m.cast_nonneg (α := ℝ)]
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), hpow_eq]
    gcongr
  refine (hnat.comp_tendsto tendsto_natAbs_cofinite).congr'
    (Eventually.of_forall fun n ↦ ?_)
    (Eventually.of_forall fun n ↦ by dsimp only [Function.comp_apply]; rw [abs_intCast_real])
  dsimp only [Function.comp_apply]
  rw [besselJ_eq_intParitySign_mul_natAbs n x₁, deriv_besselJ_eq_intParitySign_mul_natAbs n x₁,
    hankelH2Int_eq_intParitySign_mul_natAbs n x₁,
    deriv_hankelH2Int_eq_intParitySign_mul_natAbs n hx₁,
    deriv_hankelH2Int_eq_intParitySign_mul_natAbs n hx₂]
  have hs0 : (intParitySign n : ℂ) ≠ 0 := ofReal_ne_zero.mpr (intParitySign_ne_zero n)
  have hsq : (intParitySign n : ℂ) ^ 2 = 1 := by
    rw [sq, ← ofReal_mul, intParitySign_sq, ofReal_one]
  simp only [ofReal_mul]
  rw [show (η : ℂ) * ((intParitySign n : ℂ) * ((deriv (Real.besselJ (n.natAbs : ℝ)) x₁ : ℝ) : ℂ)) -
      I * η_sh * ((intParitySign n : ℂ) * (Real.besselJ (n.natAbs : ℝ) x₁ : ℂ)) =
      (intParitySign n : ℂ) * ((η : ℂ) * ((deriv (Real.besselJ (n.natAbs : ℝ)) x₁ : ℝ) : ℂ) -
        I * η_sh * (Real.besselJ (n.natAbs : ℝ) x₁ : ℂ)) by ring,
    show (η : ℂ) * ((intParitySign n : ℂ) * deriv (hankelH2Int n.natAbs) x₁) -
      I * η_sh * ((intParitySign n : ℂ) * hankelH2Int n.natAbs x₁) =
      (intParitySign n : ℂ) * ((η : ℂ) * deriv (hankelH2Int n.natAbs) x₁ -
        I * η_sh * hankelH2Int n.natAbs x₁) by ring,
    mul_div_mul_left _ _ hs0, mul_pow, hsq, one_mul]

end Complex

end


