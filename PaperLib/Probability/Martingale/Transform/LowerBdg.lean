module

public import PaperLib.Analysis.BanachLocalTheory.Kahane
public import PaperLib.Probability.Martingale.Transform.Burkholder

import PaperLib.Probability.Martingale.Transform.Isometry
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Discrete Lower Burkholder--Davis--Gundy Inequality

This module proves the discrete lower Burkholder--Davis--Gundy inequality ($1 < p < \infty$) for
real-valued martingales on a $\sigma$-finite filtered measure space by averaging Burkholder's sharp
$L^p$ martingale transform inequality over deterministic Rademacher signs and applying Khintchine's
inequality.

## Main declarations

* `MeasureTheory.martingaleBdgLowerConst`, `MeasureTheory.martingaleBdgLowerConst_def`,
  `MeasureTheory.martingaleBdgLowerConst_pos`, `MeasureTheory.martingaleBdgLowerConst_two`.
* `MeasureTheory.Martingale.integral_quadraticVariation_rpow_half_le`:
  $\int [M]_N^{p/2}\, d\mu \le B_p^p \int |M_N - M_0|^p\, d\mu$ for $1 < p < \infty$.
* `MeasureTheory.Martingale.memLp_sqrt_quadraticVariation`:
  $M_N \in L^p(\mu)$ implies $[M]_N^{1/2} \in L^p(\mu)$.
* `MeasureTheory.Martingale.eLpNorm_sqrt_quadraticVariation_le`:
  $\|[M]_N^{1/2}\|_{L^p(\mu)} \le B_p \|M_N - M_0\|_{L^p(\mu)}$ for $1 < p < \infty$.
* `MeasureTheory.exists_nontrivial_martingale_lower_bdg` and
  `MeasureTheory.exists_nonmartingale_violates_lower_bdg`: non-vacuity and sharpness witnesses on
  `Bool`.
-/

public section

open Filter PaperLib.BanachLocalTheory Set
open scoped BigOperators NNReal ENNReal MeasureTheory ProbabilityTheory

namespace MeasureTheory

/-! ### Explicit lower BDG constant -/

section Constant

/-- Explicit constant $B_p = (p^* - 1) / A_p$ in the discrete lower Burkholder--Davis--Gundy
inequality $\|[M]_N^{1/2}\|_{L^p(\mu)} \le B_p \|M_N - M_0\|_{L^p(\mu)}$ for $1 < p < \infty$,
combining Burkholder's sharp martingale transform constant $p^* - 1$ with the lower Khintchine
constant $A_p$. -/
noncomputable def martingaleBdgLowerConst (p : ℝ) : ℝ :=
  (burkholderStar p - 1) / khintchineLowerConst p

/-- Definitional formula for `martingaleBdgLowerConst`. -/
theorem martingaleBdgLowerConst_def (p : ℝ) :
    martingaleBdgLowerConst p = (burkholderStar p - 1) / khintchineLowerConst p := (rfl)

/-- Strict positivity of `martingaleBdgLowerConst p` for every $p > 1$. -/
theorem martingaleBdgLowerConst_pos {p : ℝ} (hp : 1 < p) :
    0 < martingaleBdgLowerConst p :=
  div_pos (burkholderStar_sub_one_pos hp) (khintchineLowerConst_pos p)

/-- At $p = 2$, the explicit lower BDG constant equals $1$. -/
@[simp, grind =]
theorem martingaleBdgLowerConst_two : martingaleBdgLowerConst 2 = 1 := by
  rw [martingaleBdgLowerConst_def, burkholderStar_two,
    khintchineLowerConst_of_two_le le_rfl]
  norm_num

end Constant

/-! ### Lower Burkholder--Davis--Gundy inequality ($1 < p < \infty$) -/

section LowerBdg

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
variable {ℱ : Filtration ℕ m0} [SigmaFiniteFiltration μ ℱ]

private lemma martingale_const_zero {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) :
    Martingale (fun _ ω ↦ M 0 ω) ℱ μ :=
  ⟨fun n ↦ (hM.stronglyAdapted 0).mono (ℱ.mono (Nat.zero_le n)), fun s _ _ ↦
    (condExp_of_stronglyMeasurable (ℱ.le s)
      ((hM.stronglyAdapted 0).mono (ℱ.mono (Nat.zero_le s))) (hM.integrable 0)).eventuallyEq⟩

omit [SigmaFiniteFiltration μ ℱ] in
private lemma memLp_zero_of_memLp {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) {p : ℝ} (hp : 1 < p)
    (N : ℕ) (hMN : MemLp (M N) (ENNReal.ofReal p) μ) :
    MemLp (M 0) (ENNReal.ofReal p) μ := by
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le
  exact (hMN.condExp hp1).ae_eq (hM.condExp_ae_eq (Nat.zero_le N))

private lemma integrable_and_integral_quadraticVariation_rpow_half_le_of_memLp_sub
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) {p : ℝ} (hp : 1 < p) (N : ℕ)
    (hMsub : MemLp (fun ω ↦ M N ω - M 0 ω) (ENNReal.ofReal p) μ) :
    Integrable (fun ω ↦ quadraticVariation M N ω ^ (p / 2)) μ ∧
      ∫ ω, quadraticVariation M N ω ^ (p / 2) ∂μ ≤
        martingaleBdgLowerConst p ^ p * ∫ ω, |M N ω - M 0 ω| ^ p ∂μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  let M' : ℕ → Ω → ℝ := fun n ω ↦ M n ω - M 0 ω
  have hM' : Martingale M' ℱ μ := hM.sub (martingale_const_zero hM)
  let εFun : (Fin N → ℤˣ) → ℕ → ℝ := fun ε k ↦
    if h : 0 < k ∧ k - 1 < N then ((ε ⟨k - 1, h.2⟩ : ℤ) : ℝ) else 0
  have hε_bdd : ∀ ε k, |εFun ε (k + 1)| ≤ 1 := fun ε k ↦ by
    dsimp only [εFun]
    split_ifs with h
    · rcases Int.units_eq_one_or (ε ⟨k, h.2⟩) with h1 | h1 <;> simp [h1]
    · norm_num
  have htf_eq : ∀ ε ω, MeasureTheory.martingaleTransform (fun k _ ↦ εFun ε k) M' N ω =
      ∑ k : Fin N, ε k • (M ((k : ℕ) + 1) ω - M (k : ℕ) ω) := fun ε ω ↦ by
    rw [martingaleTransform_def, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : 0 < (k : ℕ) + 1 ∧ ((k : ℕ) + 1) - 1 < N := ⟨Nat.succ_pos _, k.isLt⟩
    have hdiff : M' ((k : ℕ) + 1) ω - M' (k : ℕ) ω = M ((k : ℕ) + 1) ω - M (k : ℕ) ω := by
      dsimp only [M']; ring
    simp [εFun, hk, hdiff, Units.smul_def, zsmul_eq_mul]
  have hε_bound : ∀ ε : Fin N → ℤˣ,
      ∫ ω, |∑ k : Fin N, ε k • (M ((k : ℕ) + 1) ω - M (k : ℕ) ω)| ^ p ∂μ ≤
        (burkholderStar p - 1) ^ p * ∫ ω, |M N ω - M 0 ω| ^ p ∂μ := fun ε ↦ by
    simpa only [Real.norm_eq_abs, htf_eq ε] using
      hM'.integral_norm_martingaleTransform_const_rpow_le (hε_bdd ε) hp hMsub
  have hε_int : ∀ ε : Fin N → ℤˣ,
      Integrable (fun ω ↦ |∑ k : Fin N, ε k • (M ((k : ℕ) + 1) ω - M (k : ℕ) ω)| ^ p) μ :=
    fun ε ↦ by
      have hmem := hM'.memLp_martingaleTransform (H := fun k _ ↦ εFun ε k)
        (fun _ ↦ stronglyMeasurable_const) (fun k ↦ ae_of_all _ fun _ ↦ hε_bdd ε k) hp.le hMsub
      have h1 := hmem.integrable_norm_rpow hp_ne0 ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hp0.le] at h1
      exact h1.congr (ae_of_all _ fun ω ↦ by simp [htf_eq ε ω])
  have hexp_le : (𝔼 ε : Fin N → ℤˣ,
        ∫ ω, |∑ k : Fin N, ε k • (M ((k : ℕ) + 1) ω - M (k : ℕ) ω)| ^ p ∂μ) ≤
      (burkholderStar p - 1) ^ p * ∫ ω, |M N ω - M 0 ω| ^ p ∂μ := by
    rw [Finset.expect_eq_sum_div_card]
    refine div_le_of_le_mul₀ (Nat.cast_nonneg _)
      (mul_nonneg (Real.rpow_nonneg (burkholderStar_sub_one_pos hp).le _)
        (integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg _) p)) ?_
    calc ∑ ε : Fin N → ℤˣ,
          ∫ ω, |∑ k : Fin N, ε k • (M ((k : ℕ) + 1) ω - M (k : ℕ) ω)| ^ p ∂μ
        ≤ ∑ _ε : Fin N → ℤˣ, (burkholderStar p - 1) ^ p * ∫ ω, |M N ω - M 0 ω| ^ p ∂μ :=
          Finset.sum_le_sum fun ε _ ↦ hε_bound ε
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hswap : (𝔼 ε : Fin N → ℤˣ,
        ∫ ω, |∑ k : Fin N, ε k • (M ((k : ℕ) + 1) ω - M (k : ℕ) ω)| ^ p ∂μ) =
      ∫ ω, (𝔼 ε : Fin N → ℤˣ,
        |∑ k : Fin N, ε k • (M ((k : ℕ) + 1) ω - M (k : ℕ) ω)| ^ p) ∂μ := by
    have hsum := integral_finsetSum Finset.univ fun ε _ ↦ hε_int ε
    simp only [Finset.expect_eq_sum_div_card, div_eq_inv_mul, ← hsum, ← integral_const_mul]
  have hkhint : ∀ ω, khintchineLowerConst p ^ p * quadraticVariation M N ω ^ (p / 2) ≤
      𝔼 ε : Fin N → ℤˣ, |∑ k : Fin N, ε k • (M ((k : ℕ) + 1) ω - M (k : ℕ) ω)| ^ p := fun ω ↦ by
    let a : Fin N → ℝ := fun k ↦ M ((k : ℕ) + 1) ω - M (k : ℕ) ω
    have hk := (khintchine_scalar_bounds hp.le a).2.2.1
    have hpow := Real.rpow_le_rpow
      (mul_nonneg (khintchineLowerConst_pos p).le (PiLp.norm_nonneg' _)) hk hp0.le
    rw [Real.mul_rpow (khintchineLowerConst_pos p).le (PiLp.norm_nonneg' _),
      TauCeti.rademacherMoment_rpow_khintchine hp0.ne'] at hpow
    have hnorm : ‖WithLp.toLp 2 a‖ ^ p = quadraticVariation M N ω ^ (p / 2) := by
      have hsq : ‖WithLp.toLp 2 a‖ ^ 2 = quadraticVariation M N ω := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs, a]
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ (M (k + 1) ω - M k ω) ^ 2), quadraticVariation_def]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]
      calc ‖WithLp.toLp 2 a‖ ^ p = (‖WithLp.toLp 2 a‖ ^ 2) ^ (p / 2) := by
            rw [← Real.rpow_natCast ‖WithLp.toLp 2 a‖ 2, ← Real.rpow_mul (norm_nonneg _)]
            congr 1; push_cast; ring
        _ = quadraticVariation M N ω ^ (p / 2) := by rw [hsq]
    simpa only [Real.norm_eq_abs, hnorm] using hpow
  have hsum_int : Integrable
      (fun ω ↦ 𝔼 ε : Fin N → ℤˣ, |∑ k : Fin N, ε k • (M ((k : ℕ) + 1) ω - M (k : ℕ) ω)| ^ p) μ := by
    simp only [Finset.expect_eq_sum_div_card, div_eq_inv_mul]
    exact (integrable_finsetSum _ fun ε _ ↦ hε_int ε).const_mul _
  have hcp : 0 < khintchineLowerConst p ^ p :=
    Real.rpow_pos_of_pos (khintchineLowerConst_pos p) p
  have hqv_int : Integrable (fun ω ↦ quadraticVariation M N ω ^ (p / 2)) μ := by
    have hmeas : Measurable (fun ω ↦ quadraticVariation M N ω ^ (p / 2)) :=
      ((hM.stronglyAdapted.quadraticVariation N).mono (ℱ.le N)).measurable.pow_const (p / 2)
    refine (hsum_int.const_mul (khintchineLowerConst p ^ p)⁻¹).mono'
      hmeas.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (quadraticVariation_nonneg M N ω) _)]
    exact (le_inv_mul_iff₀ hcp).mpr (hkhint ω)
  refine ⟨hqv_int, ?_⟩
  have hint_le : khintchineLowerConst p ^ p * ∫ ω, quadraticVariation M N ω ^ (p / 2) ∂μ ≤
      (burkholderStar p - 1) ^ p * ∫ ω, |M N ω - M 0 ω| ^ p ∂μ := by
    calc khintchineLowerConst p ^ p * ∫ ω, quadraticVariation M N ω ^ (p / 2) ∂μ
        = ∫ ω, khintchineLowerConst p ^ p * quadraticVariation M N ω ^ (p / 2) ∂μ :=
          (integral_const_mul _ _).symm
      _ ≤ ∫ ω, (𝔼 ε : Fin N → ℤˣ,
            |∑ k : Fin N, ε k • (M ((k : ℕ) + 1) ω - M (k : ℕ) ω)| ^ p) ∂μ :=
          integral_mono (hqv_int.const_mul _) hsum_int hkhint
      _ ≤ _ := hswap.symm.le.trans hexp_le
  rw [martingaleBdgLowerConst_def, Real.div_rpow (burkholderStar_sub_one_pos hp).le
    (khintchineLowerConst_pos p).le, div_mul_eq_mul_div, le_div_iff₀ hcp, mul_comm]
  exact hint_le

/-- **Discrete lower Burkholder--Davis--Gundy inequality** (integral form) for real-valued
martingales ($1 < p < \infty$):
$\int [M]_N^{p/2}\, d\mu \le B_p^p \int |M_N - M_0|^p\, d\mu$. -/
theorem Martingale.integral_quadraticVariation_rpow_half_le {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ μ) {p : ℝ} (hp : 1 < p) (N : ℕ)
    (hMN : MemLp (M N) (ENNReal.ofReal p) μ) :
    ∫ ω, quadraticVariation M N ω ^ (p / 2) ∂μ ≤
      martingaleBdgLowerConst p ^ p * ∫ ω, |M N ω - M 0 ω| ^ p ∂μ :=
  (integrable_and_integral_quadraticVariation_rpow_half_le_of_memLp_sub hM hp N
    (hMN.sub (memLp_zero_of_memLp hM hp N hMN))).2

private lemma norm_sqrt_quadraticVariation_rpow {M : ℕ → Ω → ℝ} (p : ℝ) (N : ℕ) (ω : Ω) :
    ‖√(quadraticVariation M N ω)‖ ^ p = quadraticVariation M N ω ^ (p / 2) := by
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
    ← Real.rpow_mul (quadraticVariation_nonneg M N ω), one_div_mul_eq_div]

/-- **Discrete lower Burkholder--Davis--Gundy inequality** (`eLpNorm` form) for real-valued
martingales ($1 < p < \infty$):
$\|[M]_N^{1/2}\|_{L^p(\mu)} \le B_p \|M_N - M_0\|_{L^p(\mu)}$. -/
theorem Martingale.eLpNorm_sqrt_quadraticVariation_le {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ μ) {p : ℝ} (hp : 1 < p) (N : ℕ) :
    eLpNorm (fun ω ↦ √(quadraticVariation M N ω)) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (martingaleBdgLowerConst p) *
        eLpNorm (fun ω ↦ M N ω - M 0 ω) (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hB_pos : 0 < martingaleBdgLowerConst p := martingaleBdgLowerConst_pos hp
  rcases eq_top_or_lt_top (eLpNorm (fun ω ↦ M N ω - M 0 ω) (ENNReal.ofReal p) μ) with htop | hlt
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hB_pos).ne']
    exact le_top
  have hMsub : MemLp (fun ω ↦ M N ω - M 0 ω) (ENNReal.ofReal p) μ := hlt
  have ⟨hqv_int, hbd⟩ :=
    integrable_and_integral_quadraticVariation_rpow_half_le_of_memLp_sub hM hp N hMsub
  have hsqrt_meas : AEStronglyMeasurable (fun ω ↦ √(quadraticVariation M N ω)) μ :=
    (((hM.stronglyAdapted.quadraticVariation N).mono (ℱ.le N)).measurable.sqrt).aestronglyMeasurable
  have hsqrt_int : Integrable (fun ω ↦ ‖√(quadraticVariation M N ω)‖ ^ p) μ := by
    simpa only [norm_sqrt_quadraticVariation_rpow] using hqv_int
  have hsub_int : Integrable (fun ω ↦ ‖M N ω - M 0 ω‖ ^ p) μ := by
    have h1 := hMsub.integrable_norm_rpow hp_ne0 ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hp0.le] at h1
  have h_eq : ∀ {f : Ω → ℝ}, Integrable (fun ω ↦ ‖f ω‖ ^ p) μ →
      ∫⁻ ω, ‖f ω‖ₑ ^ p ∂μ = ENNReal.ofReal (∫ ω, ‖f ω‖ ^ p ∂μ) := fun hf_int ↦ by
    rw [ofReal_integral_eq_lintegral_ofReal hf_int
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
    exact lintegral_congr fun ω ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top hsqrt_meas,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top hMsub.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le, h_eq hsqrt_int, h_eq hsub_int]
  have hmom : ENNReal.ofReal (∫ ω, ‖√(quadraticVariation M N ω)‖ ^ p ∂μ) ≤
      ENNReal.ofReal (martingaleBdgLowerConst p) ^ p *
        ENNReal.ofReal (∫ ω, ‖M N ω - M 0 ω‖ ^ p ∂μ) := by
    simp_rw [norm_sqrt_quadraticVariation_rpow, Real.norm_eq_abs]
    rw [ENNReal.ofReal_rpow_of_nonneg hB_pos.le hp0.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hB_pos.le p)]
    exact ENNReal.ofReal_le_ofReal hbd
  calc ENNReal.ofReal (∫ ω, ‖√(quadraticVariation M N ω)‖ ^ p ∂μ) ^ (1 / p)
      ≤ (ENNReal.ofReal (martingaleBdgLowerConst p) ^ p *
          ENNReal.ofReal (∫ ω, ‖M N ω - M 0 ω‖ ^ p ∂μ)) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hmom (by positivity)
    _ = ENNReal.ofReal (martingaleBdgLowerConst p) *
          ENNReal.ofReal (∫ ω, ‖M N ω - M 0 ω‖ ^ p ∂μ) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

/-- If $M_N \in L^p(\mu)$ for $1 < p < \infty$, then the square root of the quadratic variation
$[M]_N^{1/2}$ belongs to $L^p(\mu)$. -/
theorem Martingale.memLp_sqrt_quadraticVariation {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ μ) {p : ℝ} (hp : 1 < p) (N : ℕ)
    (hMN : MemLp (M N) (ENNReal.ofReal p) μ) :
    MemLp (fun ω ↦ √(quadraticVariation M N ω)) (ENNReal.ofReal p) μ :=
  (hM.eLpNorm_sqrt_quadraticVariation_le hp N).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (hMN.sub (memLp_zero_of_memLp hM hp N hMN)).eLpNorm_lt_top)

end LowerBdg

/-! ### Non-vacuity and sharpness witnesses on `Bool` -/

section Witnesses

/-- Non-vacuity witness on the fair-coin probability space over `Bool`: at horizon $N = 1$,
`fairCoinWalk` has strictly positive quadratic-variation $p/2$-moment and satisfies the discrete
lower BDG bound at both $p = 3/2$ and $p = 3$. -/
theorem exists_nontrivial_martingale_lower_bdg :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (M : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧ Martingale M ℱ μ ∧
      ∀ p ∈ ({(3 / 2 : ℝ), (3 : ℝ)} : Set ℝ),
        0 < ∫ ω, quadraticVariation M 1 ω ^ (p / 2) ∂μ ∧
        ∫ ω, quadraticVariation M 1 ω ^ (p / 2) ∂μ ≤
          martingaleBdgLowerConst p ^ p * ∫ ω, |M 1 ω - M 0 ω| ^ p ∂μ := by
  let μ := ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  refine ⟨μ, fairCoinFiltration, fairCoinWalk, inferInstance, martingale_fairCoinWalk,
    fun p hp ↦ ?_⟩
  have hp1 : 1 < p := by rcases hp with rfl | rfl <;> norm_num
  have hqv : ∀ b : Bool, quadraticVariation fairCoinWalk 1 b = 1 := by
    rintro (_ | _) <;> simp [quadraticVariation_def, fairCoinWalk_succ, fairCoinWalk_zero]
  refine ⟨?_, martingale_fairCoinWalk.integral_quadraticVariation_rpow_half_le hp1 1
    (MemLp.of_bound
      ((martingale_fairCoinWalk.stronglyMeasurable 1).mono
        (fairCoinFiltration.le 1)).aestronglyMeasurable
      1 (.of_forall fun b ↦ by cases b <;> simp [fairCoinWalk_succ]))⟩
  simp_rw [hqv, Real.one_rpow]
  rw [ProbabilityTheory.integral_bernoulliMeasure]
  norm_num

/-- Sharpness witness on `Bool`: without the martingale hypothesis, a bounded adapted process
($X_0 = 0$, $X_1 = 1$, $X_2 = 0$) satisfies $[X]_2 \equiv 2$ while $X_2 - X_0 \equiv 0$, violating
any lower BDG inequality $\int [X]_2^{p/2}\, d\mu \le K \int |X_2 - X_0|^p\, d\mu$ for every
$p > 1$ and $K \in \mathbb{R}$. -/
theorem exists_nonmartingale_violates_lower_bdg :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (X : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧ StronglyAdapted ℱ X ∧ ¬ Martingale X ℱ μ ∧
      ∀ (p : ℝ), 1 < p → ∀ K : ℝ,
        K * ∫ ω, |X 2 ω - X 0 ω| ^ p ∂μ < ∫ ω, quadraticVariation X 2 ω ^ (p / 2) ∂μ := by
  let μ := ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let X : ℕ → Bool → ℝ := fun n _ ↦ if n = 1 then 1 else 0
  refine ⟨μ, fairCoinFiltration, X, inferInstance, fun _ ↦ stronglyMeasurable_const, ?_,
    fun p hp K ↦ ?_⟩
  · intro hmg
    have heq := hmg.setIntegral_eq (Nat.zero_le 1) (s := Set.univ) MeasurableSet.univ
    have h1 : ∫ b, X 1 b ∂μ = 1 := by
      rw [ProbabilityTheory.integral_bernoulliMeasure]; norm_num [X]
    rw [Measure.restrict_univ, show ∫ b, X 0 b ∂μ = 0 by simp [X], h1] at heq
    exact one_ne_zero heq.symm
  · have hqv : ∀ b : Bool, quadraticVariation X 2 b = 2 := fun _ ↦ by
      simp [quadraticVariation_def, X]; norm_num
    simp_rw [hqv, show ∀ b : Bool, X 2 b - X 0 b = 0 from fun _ ↦ by simp [X],
      abs_zero, Real.zero_rpow (zero_lt_one.trans hp).ne', integral_zero, mul_zero]
    rw [ProbabilityTheory.integral_bernoulliMeasure]
    have hpos : 0 < (2 : ℝ) ^ (p / 2) := Real.rpow_pos_of_pos zero_lt_two _
    simp only [smul_eq_mul]
    linarith

end Witnesses

end MeasureTheory
