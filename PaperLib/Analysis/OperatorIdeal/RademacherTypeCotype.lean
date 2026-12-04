module

public import PaperLib.Analysis.HarmonicAnalysis.WalshRademacher
public import PaperLib.Analysis.BanachLocalTheory.Khintchine
public import PaperLib.Analysis.OperatorIdeal.Factorable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Normed.Module.GaussianSum.Basic
public import TauCeti.Analysis.Normed.Module.RademacherSum.TypeCotype

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.ProductMeasure
import TauCeti.Analysis.Normed.Module.GaussianSum.Comparison
import TauCeti.Probability.Independence.InfinitePi

/-!
# Rademacher Type and Cotype Operator Ideals and Kwapień–Maurey Factorization

Banach operator ideals $\mathfrak{T}_p$ ($1 \le p \le 2$) and $\mathfrak{C}_q$
($2 \le q < \infty$) over $\mathbb{R}$ or $\mathbb{C}$ (Pietsch, *Operator Ideals*, 1980,
Ch.~21), the $[0, 1]$-interval Rademacher bridge, Gaussian type/cotype bounds via CLT, and
Kwapień–Maurey's $2$-factorable theorem with exact constant $1$.

Main declarations: `MeasureTheory.{integral_unitIntervalVolume_eq_intervalIntegral,
integral_Icc_unitInterval_eq_unitIntervalVolume, integral_comp_rademacherFun_eq_expect,
integral_norm_sum_rademacherFun_rpow, sqrt_integral_norm_sum_rademacherFun_sq,
rpow_integral_norm_sum_rademacherFun, integral_norm_sum_rademacherFun_sq_inner,
memLp_sum_rademacherFun}`; `ContinuousLinearMap.{rademacherTypeENorm, rademacherCotypeENorm,
gaussianSecondMoment_map_le_rademacherTypeENorm,
rpow_sum_norm_le_rademacherCotypeENorm_mul_gaussianSecondMoment,
factorableENorm_two_comp_le_cotype_mul_type,
factorableENorm_two_comp_le_cotype_mul_type_of_one_le, factorableENorm_two_id_le_cotype_mul_type}`;
`NormedSpace.BanachOperatorIdeal.{rademacherType, rademacherCotype}`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal

universe u v w

/-! ### 1. `[0, 1]` Rademacher Functions Bridge -/

namespace MeasureTheory

/-- Integrating a real function against `unitIntervalVolume` equals the interval integral on
`0..1`. -/
theorem integral_unitIntervalVolume_eq_intervalIntegral (g : ℝ → ℝ) :
    ∫ t, g t ∂unitIntervalVolume = ∫ t in (0 : ℝ)..1, g t := by
  rw [unitIntervalVolume_def, intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_set Ioo_ae_eq_Ioc]

/-- Integrating a real function over `Set.Icc (0 : ℝ) 1` equals integrating against
`unitIntervalVolume`. -/
theorem integral_Icc_unitInterval_eq_unitIntervalVolume (g : ℝ → ℝ) :
    ∫ t in Set.Icc (0 : ℝ) 1, g t = ∫ t, g t ∂unitIntervalVolume := by
  rw [unitIntervalVolume_def, setIntegral_congr_set Ioo_ae_eq_Icc.symm]

private lemma sum_binary_digits (m a : ℕ) :
    ∑ i ∈ Finset.range m, ((a / 2 ^ i) % 2) * 2 ^ i = a % 2 ^ m := by
  induction m with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have h1 := Nat.div_add_mod (a % (2 ^ m * 2)) (2 ^ m)
    rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod, mul_comm] at h1; omega

private def dyadicSignTuple (N k : ℕ) : Fin N → ℤˣ :=
  fun i ↦ if (k / 2 ^ (N - 1 - i.1)) % 2 = 0 then 1 else -1

private lemma dyadicSignTuple_injective (N : ℕ) :
    Function.Injective (fun k : Fin (2 ^ N) ↦ dyadicSignTuple N k.1) := by
  intro k₁ k₂ hk; apply Fin.ext
  rw [← Nat.mod_eq_of_lt k₁.2, ← sum_binary_digits, ← Nat.mod_eq_of_lt k₂.2, ← sum_binary_digits]
  refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_range] at hj
  let i : Fin N := ⟨N - 1 - j, by omega⟩
  have hi := congrFun hk i; have hsub : N - 1 - i.1 = j := by dsimp [i]; omega
  simp only [dyadicSignTuple, hsub] at hi
  have := Nat.mod_lt (k₁.1 / 2 ^ j) two_pos; have := Nat.mod_lt (k₂.1 / 2 ^ j) two_pos
  split_ifs at hi <;> first | exact absurd hi (by decide) |
    rw [show (k₁.1 / 2 ^ j) % 2 = (k₂.1 / 2 ^ j) % 2 by omega]

private lemma neg_one_pow_eq_ite_mod (q : ℕ) : (-1 : ℝ) ^ q = if q % 2 = 0 then 1 else -1 := by
  rw [← Nat.div_add_mod q 2, pow_add, pow_mul]
  have hm : q % 2 < 2 := Nat.mod_lt q two_pos; interval_cases q % 2 <;> norm_num

/-- Integrating any function of the first `N` sign-normalized Rademacher functions
`(r₁, …, r_N)` over `(0, 1)` equals the uniform expectation over `Fin N → ℤˣ`. -/
theorem integral_comp_rademacherFun_eq_expect {N : ℕ} (Φ : (Fin N → ℤˣ) → ℝ) :
    ∫ t, Φ (fun i : Fin N ↦ if 0 ≤ rademacherFun (i.1 + 1) t then 1 else -1)
      ∂unitIntervalVolume = 𝔼 ε : Fin N → ℤˣ, Φ ε := by
  have hstep (k : ℕ) (_ : k < 2 ^ N) (t : ℝ) (ht : t ∈ dyadicIco N k) :
      Φ (fun i : Fin N ↦ if 0 ≤ rademacherFun (i.1 + 1) t then 1 else -1) =
        Φ (dyadicSignTuple N k) := by
    congr 1; ext i; rw [rademacherFun_on_dyadicIco ht i.2, neg_one_pow_eq_ite_mod]
    by_cases hmod : (k / 2 ^ (N - 1 - i.1)) % 2 = 0 <;> simp [dyadicSignTuple, hmod]
  rw [integral_dyadicStep_unitIntervalVolume N _ (fun k ↦ Φ (dyadicSignTuple N k)) hstep]
  have hbij : Function.Bijective (fun k : Fin (2 ^ N) ↦ dyadicSignTuple N k.1) :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨dyadicSignTuple_injective N, by simp⟩
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦ Φ (dyadicSignTuple N k)) (2 ^ N), Fintype.sum_equiv
    (Equiv.ofBijective _ hbij) (fun k ↦ Φ (dyadicSignTuple N k.1)) Φ (fun _ ↦ rfl),
    Fintype.expect_eq_sum_div_card]; simp

/-- The `p`-th moment integral of a finite Rademacher-function sum on `(0, 1)` equals the
uniform sign-cube average `𝔼 ε, ‖∑ k, ε k • y k‖ ^ p`. -/
theorem integral_norm_sum_rademacherFun_rpow {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {N : ℕ} (p : ℝ) (y : Fin N → E) :
    ∫ t, ‖∑ k : Fin N, rademacherFun (k.1 + 1) t • y k‖ ^ p ∂unitIntervalVolume =
      𝔼 ε : Fin N → ℤˣ, ‖∑ k : Fin N, ε k • y k‖ ^ p := by
  have hpt (t : ℝ) : ‖∑ k : Fin N, rademacherFun (k.1 + 1) t • y k‖ ^ p =
      ‖∑ k : Fin N, (if 0 ≤ rademacherFun (k.1 + 1) t then (1 : ℤˣ) else -1) • y k‖ ^ p := by
    congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases abs_eq zero_le_one |>.1 (abs_rademacherFun (k.1 + 1) t) with h | h <;>
      simp [h, Units.smul_def]
  simp_rw [hpt]; exact integral_comp_rademacherFun_eq_expect (fun ε ↦ ‖∑ k : Fin N, ε k • y k‖ ^ p)

/-- The `L²(0, 1)` norm of a finite Rademacher-function sum equals
`TauCeti.rademacherSecondMoment`. -/
theorem sqrt_integral_norm_sum_rademacherFun_sq {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {N : ℕ} (y : Fin N → E) :
    √(∫ t, ‖∑ k : Fin N, rademacherFun (k.1 + 1) t • y k‖ ^ 2 ∂unitIntervalVolume) =
      TauCeti.rademacherSecondMoment y := by
  rw [TauCeti.rademacherSecondMoment_def]; congr 1
  simpa [Real.rpow_two] using integral_norm_sum_rademacherFun_rpow (2 : ℝ) y

/-- The `L^p(0, 1)` norm (`p ≠ 0`) of a finite Rademacher-function sum equals
`TauCeti.rademacherMomentKhintchine p`. -/
theorem rpow_integral_norm_sum_rademacherFun {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {N : ℕ} {p : ℝ} (hp : p ≠ 0) (y : Fin N → E) :
    (∫ t, ‖∑ k : Fin N, rademacherFun (k.1 + 1) t • y k‖ ^ p ∂unitIntervalVolume) ^ (1 / p) =
      TauCeti.rademacherMomentKhintchine p y := by
  have h := congrArg (· ^ (1 / p)) ((integral_norm_sum_rademacherFun_rpow p y).trans
    (TauCeti.rademacherMoment_rpow_khintchine hp y).symm)
  rwa [← Real.rpow_mul (TauCeti.rademacherMoment_nonneg_khintchine p y), mul_one_div_cancel hp,
    Real.rpow_one] at h

/-- Orthogonality identity in `L²(0, 1; H)` for any `[RCLike 𝕜]` inner product space `H`. -/
theorem integral_norm_sum_rademacherFun_sq_inner {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedSpace ℝ H] {N : ℕ} (y : Fin N → H) :
    ∫ t, ‖∑ k : Fin N, rademacherFun (k.1 + 1) t • y k‖ ^ 2 ∂unitIntervalVolume =
      ∑ k : Fin N, ‖y k‖ ^ 2 := by
  simpa [Real.rpow_two, TauCeti.expect_norm_sum_units_smul_sq 𝕜 y] using
    integral_norm_sum_rademacherFun_rpow (2 : ℝ) y

/-- Every finite Rademacher-function sum belongs to `L^p(0, 1; E)` for all `p ∈ [0, ∞]`. -/
theorem memLp_sum_rademacherFun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (p : ℝ≥0∞) (y : Fin N → E) :
    MemLp (fun t ↦ ∑ k : Fin N, rademacherFun (k.1 + 1) t • y k) p unitIntervalVolume :=
  MemLp.of_bound (Finset.stronglyMeasurable_fun_sum Finset.univ fun k _ ↦
    (measurable_rademacherFun (k.1 + 1)).stronglyMeasurable.smul_const
      (y k)).aestronglyMeasurable (∑ k : Fin N, ‖y k‖) (.of_forall fun t ↦
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_rademacherFun, one_mul]))

end MeasureTheory

/-! ### 2. Rademacher Type `p` and Cotype `q` Operator Ideals -/

section RealNormHelpers

private lemma rpow_sum_nonneg {ι : Type*} [Fintype ι] (a : ι → ℝ) (q : ℝ)
    (ha : ∀ i, 0 ≤ a i) : 0 ≤ (∑ i : ι, a i ^ q) ^ (1 / q) :=
  Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (ha i) _) _

private lemma rpow_sum_mul_const {ι : Type*} [Fintype ι] {q c : ℝ} (hq : 0 < q) (hc : 0 ≤ c)
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    (∑ i : ι, (c * a i) ^ q) ^ (1 / q) = c * (∑ i : ι, a i ^ q) ^ (1 / q) := by
  simp_rw [Real.mul_rpow hc (ha _), ← Finset.mul_sum, Real.mul_rpow (Real.rpow_nonneg hc _)
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (ha _) _), ← Real.rpow_mul hc,
    mul_one_div_cancel hq.ne', Real.rpow_one]

private lemma rpow_sum_le_mul {ι : Type*} [Fintype ι] {q c : ℝ} (hq : 0 < q) (hc : 0 ≤ c)
    {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hle : ∀ i, a i ≤ c * b i) :
    (∑ i : ι, a i ^ q) ^ (1 / q) ≤ c * (∑ i : ι, b i ^ q) ^ (1 / q) := by
  rw [← rpow_sum_mul_const hq hc hb]
  exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (ha _) _)
    (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (ha i) (hle i) hq.le) (by positivity)

private lemma rpow_sum_mono_exponent {ι : Type*} [Fintype ι] {q₁ q₂ : ℝ} (hq₁ : 0 < q₁)
    (hq : q₁ ≤ q₂) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    (∑ i : ι, a i ^ q₂) ^ (1 / q₂) ≤ (∑ i : ι, a i ^ q₁) ^ (1 / q₁) := by
  have hq₂ : 0 < q₂ := hq₁.trans_le hq
  set N₁ := (∑ i : ι, a i ^ q₁) ^ (1 / q₁); have hN₁ : 0 ≤ N₁ := rpow_sum_nonneg a q₁ ha
  have hpow : ∑ i : ι, a i ^ q₁ = N₁ ^ q₁ := by
    rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (ha _) _),
      one_div_mul_cancel hq₁.ne', Real.rpow_one]
  have hsp {t : ℝ} (ht : 0 ≤ t) : t ^ q₂ = t ^ (q₂ - q₁) * t ^ q₁ := by
    rw [← Real.rpow_add' ht (by linarith), sub_add_cancel]
  refine (Real.rpow_le_rpow_iff (rpow_sum_nonneg a q₂ ha) hN₁ hq₂).1 ?_
  rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (ha _) _),
    one_div_mul_cancel hq₂.ne', Real.rpow_one]
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (by rw [← Finset.mul_sum, hpow, ← hsp hN₁])
  have hc : a i ≤ N₁ := (Real.rpow_le_rpow_iff (ha i) hN₁ hq₁).1
    (hpow ▸ Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (ha j) _) (Finset.mem_univ i))
  rw [hsp (ha i)]; exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (ha i) hc (sub_nonneg.2 hq)) (Real.rpow_nonneg (ha i) _)

private lemma rpow_sum_eq_zero_iff {ι : Type*} [Fintype ι] {q : ℝ} (hq : 0 < q)
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) : (∑ i : ι, a i ^ q) ^ (1 / q) = 0 ↔ ∀ i : ι, a i = 0 := by
  rw [Real.rpow_eq_zero (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (ha _) _)
    (one_div_pos.2 hq).ne', Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Real.rpow_nonneg (ha _) _]
  exact forall_congr' fun i ↦ ⟨fun hi ↦ (Real.rpow_eq_zero (ha i) hq.ne').1
    (hi (Finset.mem_univ i)), fun hi ↦ by simp [hi, Real.zero_rpow hq.ne']⟩

private lemma rpow_sum_const_real (m : ℕ) {q a : ℝ} (hq : 0 < q) (ha : 0 ≤ a) :
    (∑ _ : Fin (m + 1), a ^ q) ^ (1 / q) = ((m + 1 : ℝ) ^ (1 / q)) * a := by
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg ha _), ← Real.rpow_mul ha,
    mul_one_div_cancel hq.ne', Real.rpow_one]

private lemma ofReal_rpow_witness_le_div {m : ℕ} {e₁ e₂ a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    ENNReal.ofReal ((m + 1 : ℝ) ^ (e₁ - e₂) * (a / b)) ≤
      ENNReal.ofReal ((m + 1 : ℝ) ^ e₁ * a) / ENNReal.ofReal ((m + 1 : ℝ) ^ e₂ * b) := by
  have hm : (0 : ℝ) < m + 1 := by positivity
  rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 (by positivity)).ne')
    (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_; rw [Real.rpow_sub hm]
  have h2 : (m + 1 : ℝ) ^ e₂ ≠ 0 := (Real.rpow_pos_of_pos hm _).ne'
  field_simp [hb.ne', h2]; exact le_rfl

private lemma ofReal_le_top_mul_of {a b : ℝ} (hb : 0 ≤ b) (hz : b = 0 → a = 0) :
    ENNReal.ofReal a ≤ ∞ * ENNReal.ofReal b := by
  rcases eq_or_lt_of_le hb with rfl | hpos
  · simp [hz rfl]
  · rw [ENNReal.top_mul (ENNReal.ofReal_ne_zero_iff.2 hpos)]; exact le_top

private lemma rpow_half_sq {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    ((∑ i : ι, a i ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 = ∑ i : ι, a i ^ (2 : ℝ) := by
  simp_rw [Real.rpow_two, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma rademacherSecondMoment_unique {E : Type*} [SeminormedAddCommGroup E] (z : E) :
    TauCeti.rademacherSecondMoment (fun _ : Fin 1 ↦ z) = ‖z‖ := by
  rw [TauCeti.rademacherSecondMoment_def]; simp [Finset.univ_unique]

private lemma rademacherSecondMoment_add_le {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup E] (u v : ι → E) :
    TauCeti.rademacherSecondMoment (u + v) ≤
      TauCeti.rademacherSecondMoment u + TauCeti.rademacherSecondMoment v := by
  refine TauCeti.rademacherSecondMoment_le_of_sq_le (add_nonneg
    (TauCeti.rademacherSecondMoment_nonneg u) (TauCeti.rademacherSecondMoment_nonneg v)) ?_
  have hsq := Finset.expect_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι → ℤˣ))
    (fun ε ↦ ‖∑ i, ε i • u i‖) (fun ε ↦ ‖∑ i, ε i • v i‖)
  rw [← TauCeti.rademacherSecondMoment_sq u, ← TauCeti.rademacherSecondMoment_sq v,
    ← mul_pow] at hsq
  have hcs := (sq_le_sq₀ (Finset.expect_nonneg fun _ _ ↦ by positivity) (mul_nonneg
    (TauCeti.rademacherSecondMoment_nonneg u) (TauCeti.rademacherSecondMoment_nonneg v))).1 hsq
  have hexp : 𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • (u + v) i‖ ^ 2 ≤
      TauCeti.rademacherSecondMoment u ^ 2 + 2 * 𝔼 ε : ι → ℤˣ,
        (‖∑ i, ε i • u i‖ * ‖∑ i, ε i • v i‖) + TauCeti.rademacherSecondMoment v ^ 2 := by
    rw [TauCeti.rademacherSecondMoment_sq u, TauCeti.rademacherSecondMoment_sq v,
      Finset.mul_expect, ← Finset.expect_add_distrib, ← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun ε _ ↦ ?_
    have hsm : ∑ i, ε i • (u + v) i = ∑ i, ε i • u i + ∑ i, ε i • v i := by
      simp_rw [Pi.add_apply, smul_add, Finset.sum_add_distrib]
    linarith [pow_le_pow_left₀ (norm_nonneg _) (hsm ▸ norm_add_le _ _) 2]
  nlinarith

private lemma iSup_eq_top_of_rpow_witness {r a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (f : ℝ≥0∞) (h : ∀ m : ℕ, ENNReal.ofReal ((m + 1 : ℝ) ^ r * (a / b)) ≤ f) : f = ∞ := by
  have hlim : Tendsto (fun m : ℕ ↦ (m + 1 : ℝ) ^ r * (a / b)) atTop atTop := ((tendsto_rpow_atTop
    hr).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).atTop_mul_const
      (div_pos ha hb)
  rw [eq_top_iff]; refine le_of_forall_lt fun c hc ↦ ?_; lift c to ℝ≥0 using hc.ne
  obtain ⟨m, hm⟩ := (hlim.eventually_gt_atTop (c : ℝ)).exists
  simpa using ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hm).trans_le (h m)

private lemma norm_comp_eq_zero_of_enorm_eq_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E₀ E F : Type*} [SeminormedAddCommGroup E₀] [NormedSpace 𝕜 E₀]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) {B : E₀ →L[𝕜] E} (hB : ‖B‖ₑ = 0) (v : E₀) : ‖(T.comp B) v‖ = 0 := by
  have hB' : ‖B‖ = 0 := by simpa using congrArg ENNReal.toReal hB
  exact le_antisymm ((T.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (B.le_opNorm _)
    (norm_nonneg T)).trans (by simp [hB']))) (norm_nonneg _)

private lemma iSup₂_div_le_iff {α : Type*} {β : α → Type*} (f g : ∀ a, β a → ℝ≥0∞)
    (hg : ∀ a b, g a b ≠ ∞) {C : ℝ≥0∞} (hC : C ≠ ∞) :
    (⨆ (a : α) (b : β a), f a b / g a b) ≤ C ↔ ∀ a b, f a b ≤ C * g a b := by
  simp only [iSup_le_iff]
  exact forall₂_congr fun a b ↦ ENNReal.div_le_iff_le_mul (Or.inr hC) (Or.inl (hg a b))

private lemma lowerSemicontinuous_of_le_iff_continuous {X α : Type*} [TopologicalSpace X]
    {β : α → Type*} (g : X → ℝ≥0∞) (num : ∀ a, β a → X → ℝ) (den : ∀ a, β a → ℝ)
    (hnum : ∀ a b, Continuous (num a b)) (hdn : ∀ a b, 0 ≤ den a b)
    (hiff : ∀ c ≠ ∞, ∀ x, g x ≤ c ↔
      ∀ a (b : β a), ENNReal.ofReal (num a b x) ≤ c * ENNReal.ofReal (den a b)) :
    LowerSemicontinuous g := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro c
  rcases eq_or_ne c ∞ with rfl | hc
  · convert isClosed_univ; ext; simp
  have hpre : g ⁻¹' Set.Iic c = ⋂ (a : α) (b : β a), {x | num a b x ≤ c.toReal * den a b} := by
    ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iInter, Set.mem_ofPred_eq, hiff c hc x]
    refine forall₂_congr fun a b ↦ ?_; nth_rw 1 [← ENNReal.ofReal_toReal hc]
    rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg (hdn a b))]
  rw [hpre]; exact isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
    isClosed_le (hnum a b) continuous_const

private lemma eq_zero_of_enorm_le_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {T : E →L[𝕜] F} (h : ‖T‖ₑ ≤ 0) : T = 0 := by
  ext x; exact norm_eq_zero.1 <| le_antisymm ((T.le_opNorm x).trans <|
    mul_nonpos_of_nonpos_of_nonneg (ENNReal.ofReal_eq_zero.1 (le_antisymm (ofReal_norm T ▸ h)
      bot_le)) (norm_nonneg x)) (norm_nonneg _)

end RealNormHelpers

namespace ContinuousLinearMap

section TypeENorm

variable {𝕜 : Type u} [NormedField 𝕜] {E : Type v} {F : Type w}
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Extended Rademacher type `p` operator gauge `T_p(T) ∈ [0, ∞]`. -/
def rademacherTypeENorm (p : ℝ) (T : E →L[𝕜] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (x : Fin n → E), ENNReal.ofReal (TauCeti.rademacherSecondMoment (fun i ↦ T (x i))) /
    ENNReal.ofReal ((∑ i : Fin n, ‖x i‖ ^ p) ^ (1 / p))

/-- Definitional unfolding of `rademacherTypeENorm`. -/
theorem rademacherTypeENorm_def (p : ℝ) (T : E →L[𝕜] F) : T.rademacherTypeENorm p =
    ⨆ (n : ℕ) (x : Fin n → E), ENNReal.ofReal (TauCeti.rademacherSecondMoment (fun i ↦ T (x i))) /
      ENNReal.ofReal ((∑ i : Fin n, ‖x i‖ ^ p) ^ (1 / p)) := by rfl

/-- Each finite family bounds `rademacherTypeENorm` from below. -/
theorem rademacherSecondMoment_div_le_rademacherTypeENorm (p : ℝ) (T : E →L[𝕜] F) {n : ℕ}
    (x : Fin n → E) :
    ENNReal.ofReal (TauCeti.rademacherSecondMoment (fun i ↦ T (x i))) /
      ENNReal.ofReal ((∑ i : Fin n, ‖x i‖ ^ p) ^ (1 / p)) ≤ T.rademacherTypeENorm p :=
  rademacherTypeENorm_def p T ▸ le_iSup₂ (f := fun (n : ℕ) (x : Fin n → E) ↦
    ENNReal.ofReal (TauCeti.rademacherSecondMoment (fun i ↦ T (x i))) /
      ENNReal.ofReal ((∑ i : Fin n, ‖x i‖ ^ p) ^ (1 / p))) n x

/-- Characterization of a finite upper bound on `rademacherTypeENorm`. -/
theorem rademacherTypeENorm_le_iff (p : ℝ) {T : E →L[𝕜] F} {C : ℝ≥0∞} (hC : C ≠ ∞) :
    T.rademacherTypeENorm p ≤ C ↔ ∀ (n : ℕ) (x : Fin n → E),
      ENNReal.ofReal (TauCeti.rademacherSecondMoment (fun i ↦ T (x i))) ≤
        C * ENNReal.ofReal ((∑ i : Fin n, ‖x i‖ ^ p) ^ (1 / p)) :=
  rademacherTypeENorm_def p T ▸ iSup₂_div_le_iff _ _ (fun _ _ ↦ ENNReal.ofReal_ne_top) hC

/-- Real characterization of `T.rademacherTypeENorm p ≤ ENNReal.ofReal C` (`0 ≤ C`). -/
theorem rademacherTypeENorm_le_ofReal_iff (p : ℝ) {T : E →L[𝕜] F} {C : ℝ}
    (hC : 0 ≤ C) : T.rademacherTypeENorm p ≤ ENNReal.ofReal C ↔ ∀ (n : ℕ) (x : Fin n → E),
      TauCeti.rademacherSecondMoment (fun i ↦ T (x i)) ≤
        C * (∑ i : Fin n, ‖x i‖ ^ p) ^ (1 / p) := by
  rw [rademacherTypeENorm_le_iff p ENNReal.ofReal_ne_top]
  exact forall₂_congr fun n x ↦ by
    rw [← ENNReal.ofReal_mul hC,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (rpow_sum_nonneg _ p fun _ ↦ norm_nonneg _))]

/-- Rademacher type `p` (`0 < p`) inequality for families indexed by any finite type. -/
theorem rademacherSecondMoment_map_le_rademacherTypeENorm {p : ℝ} (hp : 0 < p) (T : E →L[𝕜] F)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → E) :
    ENNReal.ofReal (TauCeti.rademacherSecondMoment (fun i ↦ T (x i))) ≤
      T.rademacherTypeENorm p * ENNReal.ofReal ((∑ i : ι, ‖x i‖ ^ p) ^ (1 / p)) := by
  let e := Fintype.equivFin ι
  rcases eq_or_ne (T.rademacherTypeENorm p) ∞ with htop | hfin
  · rw [htop]; refine ofReal_le_top_mul_of (rpow_sum_nonneg _ p fun _ ↦ norm_nonneg _)
      fun h0 ↦ le_antisymm ((TauCeti.rademacherSecondMoment_le_sum_norm _).trans_eq
        (Finset.sum_eq_zero fun i _ ↦ ?_)) (TauCeti.rademacherSecondMoment_nonneg _)
    have hxi : Inseparable (x i) 0 := Metric.inseparable_iff.2 (by
      simp [dist_zero_right, (rpow_sum_eq_zero_iff hp fun _ ↦ norm_nonneg _).1 h0 i])
    simpa [dist_zero_right] using (hxi.map T.continuous).dist_eq_zero
  · have h := (rademacherTypeENorm_le_iff p hfin).1 le_rfl (Fintype.card ι) (fun i ↦ x (e.symm i))
    rwa [show (fun i ↦ T (x (e.symm i))) = (fun i ↦ T (x i)) ∘ e.symm from rfl,
      TauCeti.rademacherSecondMoment_comp_equiv e.symm (fun i ↦ T (x i)),
      e.symm.sum_comp (fun i ↦ ‖x i‖ ^ p)] at h

/-- The zero operator has `rademacherTypeENorm` equal to `0`. -/
@[simp]
theorem rademacherTypeENorm_zero (p : ℝ) : (0 : E →L[𝕜] F).rademacherTypeENorm p = 0 :=
  le_antisymm (iSup₂_le fun n _ ↦ by simp [show (fun _ : Fin n ↦ (0 : F)) = 0 from rfl]) bot_le

/-- Absolute homogeneity of `rademacherTypeENorm`. -/
@[simp]
theorem rademacherTypeENorm_smul (p : ℝ) (c : 𝕜) (T : E →L[𝕜] F) :
    (c • T).rademacherTypeENorm p = ‖c‖ₑ * T.rademacherTypeENorm p := by
  have hterm (n : ℕ) (x : Fin n → E) :
      ENNReal.ofReal (TauCeti.rademacherSecondMoment (fun i ↦ (c • T) (x i))) =
        ‖c‖ₑ * ENNReal.ofReal (TauCeti.rademacherSecondMoment (fun i ↦ T (x i))) := by
    rw [show (fun i ↦ (c • T) (x i)) = fun i ↦ c • T (x i) from rfl,
      TauCeti.rademacherSecondMoment_smul, ENNReal.ofReal_mul (norm_nonneg c), ofReal_norm]
  simp only [rademacherTypeENorm_def, hterm, mul_div_assoc, ENNReal.mul_iSup]

/-- Negation invariance of `rademacherTypeENorm`. -/
@[simp]
theorem rademacherTypeENorm_neg (p : ℝ) (T : E →L[𝕜] F) :
    (-T).rademacherTypeENorm p = T.rademacherTypeENorm p := by
  simpa using rademacherTypeENorm_smul p (-1 : 𝕜) T

/-- Subadditivity of `rademacherTypeENorm`. -/
theorem rademacherTypeENorm_add_le (p : ℝ) (S T : E →L[𝕜] F) :
    (S + T).rademacherTypeENorm p ≤ S.rademacherTypeENorm p + T.rademacherTypeENorm p := by
  refine iSup₂_le fun n x ↦ (ENNReal.div_le_div_right ((ENNReal.ofReal_le_ofReal
    (rademacherSecondMoment_add_le (fun i ↦ S (x i)) (fun i ↦ T (x i)))).trans_eq
    (ENNReal.ofReal_add (TauCeti.rademacherSecondMoment_nonneg _)
      (TauCeti.rademacherSecondMoment_nonneg _))) _).trans ?_
  rw [ENNReal.add_div]; exact add_le_add (S.rademacherSecondMoment_div_le_rademacherTypeENorm p x)
    (T.rademacherSecondMoment_div_le_rademacherTypeENorm p x)

/-- Monotonicity in the exponent: `T.rademacherTypeENorm p₁ ≤ T.rademacherTypeENorm p₂` for
`0 < p₁ ≤ p₂`. -/
theorem rademacherTypeENorm_mono_exp {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp : p₁ ≤ p₂)
    (T : E →L[𝕜] F) : T.rademacherTypeENorm p₁ ≤ T.rademacherTypeENorm p₂ :=
  iSup₂_le fun _ x ↦ (ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal
    (rpow_sum_mono_exponent hp₁ hp fun _ ↦ norm_nonneg _)) _).trans
    (T.rademacherSecondMoment_div_le_rademacherTypeENorm p₂ x)

/-- Bridge to `TauCeti.HasType` on `ContinuousLinearMap.id 𝕜 E` (`0 < p`). -/
theorem rademacherTypeENorm_id_le_iff_hasType {p : ℝ} (hp : 0 < p) (C : ℝ≥0) :
    (ContinuousLinearMap.id 𝕜 E).rademacherTypeENorm p ≤ (C : ℝ≥0∞) ↔
      TauCeti.HasType E (ENNReal.ofReal p) C := by
  rw [ENNReal.coe_nnreal_eq, rademacherTypeENorm_le_ofReal_iff p C.coe_nonneg,
    TauCeti.hasType_iff]
  refine forall₂_congr fun n x ↦ ?_; have hto : (ENNReal.ofReal p).toReal = p :=
    ENNReal.toReal_ofReal hp.le
  rw [PiLp.norm_eq_sum (p := ENNReal.ofReal p) (by rwa [hto]), hto]; rfl

end TypeENorm

section TypeENormNontrivial

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜] {E : Type v} {F : Type w}
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Lower semicontinuity of `rademacherTypeENorm p` in the operator-norm topology. -/
theorem lowerSemicontinuous_rademacherTypeENorm (p : ℝ) :
    LowerSemicontinuous (rademacherTypeENorm p : (E →L[𝕜] F) → ℝ≥0∞) := by
  refine lowerSemicontinuous_of_le_iff_continuous (α := ℕ) (β := fun n ↦ Fin n → E)
    (rademacherTypeENorm p) (fun n x T ↦ TauCeti.rademacherSecondMoment (fun i ↦ T (x i)))
    (fun n x ↦ (∑ i : Fin n, ‖x i‖ ^ p) ^ (1 / p)) (fun n x ↦ ?_)
    (fun _ _ ↦ rpow_sum_nonneg _ p fun _ ↦ norm_nonneg _)
    (fun c hc T ↦ rademacherTypeENorm_le_iff p hc)
  simp_rw [TauCeti.rademacherSecondMoment_def, Fintype.expect_eq_sum_div_card]
  exact Continuous.sqrt <| (continuous_finsetSum Finset.univ fun ε _ ↦ (Continuous.norm <|
    continuous_finsetSum Finset.univ fun i _ ↦
      ((ContinuousLinearMap.apply 𝕜 F (x i)).continuous).const_smul (ε i)).pow 2).div_const _

/-- The extended Rademacher type `p` (`0 < p`) gauge dominates the extended operator norm. -/
theorem enorm_le_rademacherTypeENorm {p : ℝ} (hp : 0 < p) (T : E →L[𝕜] F) :
    ‖T‖ₑ ≤ T.rademacherTypeENorm p := by
  refine T.opENorm_le_bound fun x₀ ↦ ?_
  have h1 := T.rademacherSecondMoment_map_le_rademacherTypeENorm hp (fun _ : Fin 1 ↦ x₀)
  simpa [← Real.rpow_mul (norm_nonneg x₀), hp.ne', rademacherSecondMoment_unique,
    ofReal_norm] using h1

/-- Left ideal inequality for `rademacherTypeENorm`. -/
theorem rademacherTypeENorm_comp_left_le {F₀ : Type*} [SeminormedAddCommGroup F₀]
    [NormedSpace 𝕜 F₀] (p : ℝ) (A : F →L[𝕜] F₀) (T : E →L[𝕜] F) :
    (A.comp T).rademacherTypeENorm p ≤ ‖A‖ₑ * T.rademacherTypeENorm p := by
  refine iSup₂_le fun n x ↦ (ENNReal.div_le_div_right ((ENNReal.ofReal_le_ofReal
    (TauCeti.rademacherSecondMoment_map_le A A.le_opNorm
      (fun i ↦ T (x i)))).trans_eq
    (by rw [ENNReal.ofReal_mul (norm_nonneg A), ofReal_norm])) _).trans ?_
  rw [mul_div_assoc]; gcongr; exact T.rademacherSecondMoment_div_le_rademacherTypeENorm p x

/-- Right ideal inequality for `rademacherTypeENorm` (`0 < p`). -/
theorem rademacherTypeENorm_comp_right_le {E₀ : Type*} [SeminormedAddCommGroup E₀]
    [NormedSpace 𝕜 E₀] {p : ℝ} (hp : 0 < p) (T : E →L[𝕜] F) (B : E₀ →L[𝕜] E) :
    (T.comp B).rademacherTypeENorm p ≤ T.rademacherTypeENorm p * ‖B‖ₑ := by
  rcases eq_or_ne (T.rademacherTypeENorm p) ∞ with hT | hT
  · rcases eq_or_ne ‖B‖ₑ 0 with hB | hB
    · suffices (T.comp B).rademacherTypeENorm p = 0 by simp [this]
      refine le_antisymm ((rademacherTypeENorm_le_iff p ENNReal.zero_ne_top).2 fun n x ↦ ?_) bot_le
      have hzm : TauCeti.rademacherSecondMoment (fun i ↦ (T.comp B) (x i)) = 0 := le_antisymm
        ((TauCeti.rademacherSecondMoment_le_sum_norm _).trans_eq <|
          Finset.sum_eq_zero fun i _ ↦ norm_comp_eq_zero_of_enorm_eq_zero T hB (x i))
        (TauCeti.rademacherSecondMoment_nonneg _)
      rw [hzm, ENNReal.ofReal_zero, zero_mul]
    · simp [hT, ENNReal.top_mul hB]
  · rw [rademacherTypeENorm_le_iff p (ENNReal.mul_ne_top hT eNorm_ne_top)]; intro n x
    refine (T.rademacherSecondMoment_map_le_rademacherTypeENorm hp (fun i ↦ B (x i))).trans ?_
    rw [mul_assoc, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg B)]
    exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal <| rpow_sum_le_mul hp (norm_nonneg B)
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) fun i ↦ B.le_opNorm (x i)) bot_le

/-- Two-sided operator-ideal inequality for `rademacherTypeENorm` (`0 < p`). -/
theorem rademacherTypeENorm_comp_comp_le {E₀ F₀ : Type*} [SeminormedAddCommGroup E₀]
    [NormedSpace 𝕜 E₀] [SeminormedAddCommGroup F₀] [NormedSpace 𝕜 F₀] {p : ℝ} (hp : 0 < p)
    (A : F →L[𝕜] F₀) (T : E →L[𝕜] F) (B : E₀ →L[𝕜] E) :
    (A.comp (T.comp B)).rademacherTypeENorm p ≤ ‖A‖ₑ * T.rademacherTypeENorm p * ‖B‖ₑ :=
  (rademacherTypeENorm_comp_left_le p A (T.comp B)).trans <| (mul_le_mul_of_nonneg_left
    (rademacherTypeENorm_comp_right_le hp T B) bot_le).trans_eq (mul_assoc _ _ _).symm

/-- For `0 < p ≤ 1`, every bounded operator satisfies `T.rademacherTypeENorm p ≤ ‖T‖ₑ`. -/
theorem rademacherTypeENorm_le_enorm_of_le_one {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (T : E →L[𝕜] F) : T.rademacherTypeENorm p ≤ ‖T‖ₑ := by
  rw [← ofReal_norm, rademacherTypeENorm_le_ofReal_iff p (norm_nonneg T)]; intro n x
  refine (TauCeti.rademacherSecondMoment_le_sum_norm _).trans <| ((Finset.sum_le_sum fun i _ ↦
    T.le_opNorm (x i)).trans_eq (Finset.mul_sum _ _ _).symm).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg T))
  simpa [Real.rpow_one] using rpow_sum_mono_exponent hp0 hp1 (fun i ↦ norm_nonneg (x i))

/-- For `0 < p ≤ 1`, `T.rademacherTypeENorm p = ‖T‖ₑ`. -/
theorem rademacherTypeENorm_eq_enorm_of_le_one {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (T : E →L[𝕜] F) : T.rademacherTypeENorm p = ‖T‖ₑ :=
  le_antisymm (rademacherTypeENorm_le_enorm_of_le_one hp0 hp1 T)
    (enorm_le_rademacherTypeENorm hp0 T)

/-- Domain type bound: `TauCeti.HasType E (ofReal p) C → T.rademacherTypeENorm p ≤ ‖T‖ₑ * C`. -/
theorem rademacherTypeENorm_le_of_hasType_dom {p : ℝ} (hp : 0 < p) {C : ℝ≥0}
    (hE : TauCeti.HasType E (ENNReal.ofReal p) C) (T : E →L[𝕜] F) :
    T.rademacherTypeENorm p ≤ ‖T‖ₑ * C := by
  simpa only [comp_id] using (rademacherTypeENorm_comp_left_le p T (.id 𝕜 E)).trans
    (mul_le_mul_of_nonneg_left ((rademacherTypeENorm_id_le_iff_hasType hp C).2 hE) bot_le)

/-- Codomain type bound:
`TauCeti.HasType F (ofReal p) C → T.rademacherTypeENorm p ≤ C * ‖T‖ₑ`. -/
theorem rademacherTypeENorm_le_of_hasType_cod {p : ℝ} (hp : 0 < p) {C : ℝ≥0}
    (hF : TauCeti.HasType F (ENNReal.ofReal p) C) (T : E →L[𝕜] F) :
    T.rademacherTypeENorm p ≤ C * ‖T‖ₑ := by
  simpa only [id_comp] using (rademacherTypeENorm_comp_right_le hp (.id 𝕜 F) T).trans
    (mul_le_mul_of_nonneg_right ((rademacherTypeENorm_id_le_iff_hasType hp C).2 hF) bot_le)

end TypeENormNontrivial

section TypeENormNontrivialNormed

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜] {E : Type v} {F : Type w}
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- For separated `F`, `rademacherTypeENorm p` (`0 < p`) vanishes only on the zero operator. -/
@[simp]
theorem rademacherTypeENorm_eq_zero_iff {p : ℝ} (hp : 0 < p) {T : E →L[𝕜] F} :
    T.rademacherTypeENorm p = 0 ↔ T = 0 :=
  ⟨fun h ↦ eq_zero_of_enorm_le_zero ((T.enorm_le_rademacherTypeENorm hp).trans_eq h),
    fun h ↦ by rw [h, rademacherTypeENorm_zero]⟩

end TypeENormNontrivialNormed

section TypeENormRCLike

variable {𝕜 : Type u} [RCLike 𝕜] {E : Type v} {F : Type w}
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Cross-norm identity on rank-one operators `φ.smulRight y` for `0 < p ≤ 2`. -/
@[simp]
theorem rademacherTypeENorm_smulRight {p : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2) (φ : StrongDual 𝕜 E)
    (y : F) : (φ.smulRight y).rademacherTypeENorm p = ‖φ‖ₑ * ‖y‖ₑ := by
  refine le_antisymm ?_ ?_; swap
  · rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg φ),
      ← norm_smulRight_apply, ofReal_norm]
    exact enorm_le_rademacherTypeENorm hp0 _
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg φ),
    rademacherTypeENorm_le_ofReal_iff p (mul_nonneg (norm_nonneg φ) (norm_nonneg y))]
  intro n x
  rw [show (fun i ↦ (φ.smulRight y) (x i)) = fun i ↦ φ (x i) • y from rfl,
    TauCeti.rademacherSecondMoment_smul_const, TauCeti.rademacherSecondMoment_eq_norm_toLp_two 𝕜,
    PiLp.norm_eq_sum (p := 2) (by norm_num), ENNReal.toReal_ofNat]
  dsimp only
  have hle : (∑ i : Fin n, ‖φ (x i)‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
      ‖φ‖ * (∑ i : Fin n, ‖x i‖ ^ p) ^ (1 / p) :=
    (rpow_sum_mono_exponent hp0 hp2 fun _ ↦ norm_nonneg _).trans (rpow_sum_le_mul hp0
      (norm_nonneg φ) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) fun i ↦ φ.le_opNorm (x i))
  exact (mul_le_mul_of_nonneg_right hle (norm_nonneg y)).trans_eq (by ring)

/-- When the codomain is a Hilbert space over `ℝ` or `ℂ`, `T.rademacherTypeENorm 2 = ‖T‖ₑ`. -/
theorem rademacherTypeENorm_two_eq_enorm_of_innerProductSpace {H : Type w}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (T : E →L[𝕜] H) :
    T.rademacherTypeENorm 2 = ‖T‖ₑ := by
  refine le_antisymm ?_ (enorm_le_rademacherTypeENorm zero_lt_two T)
  rw [← ofReal_norm, rademacherTypeENorm_le_ofReal_iff 2 (norm_nonneg T)]; intro n x
  rw [TauCeti.rademacherSecondMoment_eq_norm_toLp_two 𝕜,
    PiLp.norm_eq_sum (p := 2) (by norm_num), ENNReal.toReal_ofNat]
  exact rpow_sum_le_mul zero_lt_two (norm_nonneg T) (fun i ↦ norm_nonneg (T (x i)))
    (fun i ↦ norm_nonneg (x i)) fun i ↦ T.le_opNorm (x i)

end TypeENormRCLike

section TypeENormRCLikeNormed

variable {𝕜 : Type u} [RCLike 𝕜] {E : Type v} {F : Type w}
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

private lemma exists_pos_norm_map_of_ne_zero {T : E →L[𝕜] F} (hT : T ≠ 0) :
    ∃ x₀ : E, 0 < ‖T x₀‖ ∧ 0 < ‖x₀‖ := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : E, T x₀ ≠ 0 := by by_contra! hall; exact hT (ext hall)
  refine ⟨x₀, norm_pos_iff.2 hx₀, ?_⟩; by_contra! hle
  have hle' := T.le_opNorm x₀; rw [le_antisymm hle (norm_nonneg x₀), mul_zero] at hle'
  linarith [norm_pos_iff.2 hx₀]

/-- Every nonzero bounded operator over `ℝ` or `ℂ` has `rademacherTypeENorm p = ∞` for
`2 < p`. -/
theorem rademacherTypeENorm_eq_top_of_two_lt {p : ℝ} (hp : 2 < p) {T : E →L[𝕜] F} (hT : T ≠ 0) :
    T.rademacherTypeENorm p = ∞ := by
  let _ : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ 𝕜 F
  have hp0 : 0 < p := two_pos.trans hp
  obtain ⟨x₀, hTx₀_pos, hx₀_pos⟩ := exists_pos_norm_map_of_ne_zero hT
  refine iSup_eq_top_of_rpow_witness hTx₀_pos hx₀_pos
    (by rw [sub_pos, one_div_lt_one_div hp0 two_pos]; exact hp) _ fun m ↦ ?_
  refine (ofReal_rpow_witness_le_div (norm_nonneg (T x₀)) hx₀_pos).trans ?_
  rw [← show TauCeti.rademacherSecondMoment (fun _ : Fin (m + 1) ↦ T x₀) =
      ((m + 1 : ℝ) ^ (1 / 2 : ℝ)) * ‖T x₀‖ from by
    simpa [Real.sqrt_eq_rpow] using TauCeti.rademacherSecondMoment_const (ι := Fin (m + 1)) (T x₀),
    ← rpow_sum_const_real m hp0 (norm_nonneg x₀)]
  exact T.rademacherSecondMoment_div_le_rademacherTypeENorm p (fun _ : Fin (m + 1) ↦ x₀)

end TypeENormRCLikeNormed

section CotypeENorm

variable {𝕜 : Type u} [RCLike 𝕜] {E : Type v} {F : Type w}
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Extended Rademacher cotype `q` operator gauge `C_q(T) ∈ [0, ∞]`. -/
def rademacherCotypeENorm (q : ℝ) (T : E →L[𝕜] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (x : Fin n → E), ENNReal.ofReal ((∑ i : Fin n, ‖T (x i)‖ ^ q) ^ (1 / q)) /
    ENNReal.ofReal (TauCeti.rademacherSecondMoment x)

/-- Definitional unfolding of `rademacherCotypeENorm`. -/
theorem rademacherCotypeENorm_def (q : ℝ) (T : E →L[𝕜] F) : T.rademacherCotypeENorm q =
    ⨆ (n : ℕ) (x : Fin n → E), ENNReal.ofReal ((∑ i : Fin n, ‖T (x i)‖ ^ q) ^ (1 / q)) /
      ENNReal.ofReal (TauCeti.rademacherSecondMoment x) := by rfl

/-- Each finite family bounds `rademacherCotypeENorm` from below. -/
theorem rpow_sum_div_rademacherSecondMoment_le_rademacherCotypeENorm (q : ℝ) (T : E →L[𝕜] F)
    {n : ℕ} (x : Fin n → E) :
    ENNReal.ofReal ((∑ i : Fin n, ‖T (x i)‖ ^ q) ^ (1 / q)) /
      ENNReal.ofReal (TauCeti.rademacherSecondMoment x) ≤ T.rademacherCotypeENorm q :=
  rademacherCotypeENorm_def q T ▸ le_iSup₂ (f := fun (n : ℕ) (x : Fin n → E) ↦
    ENNReal.ofReal ((∑ i : Fin n, ‖T (x i)‖ ^ q) ^ (1 / q)) /
      ENNReal.ofReal (TauCeti.rademacherSecondMoment x)) n x

/-- Characterization of a finite upper bound on `rademacherCotypeENorm`. -/
theorem rademacherCotypeENorm_le_iff (q : ℝ) {T : E →L[𝕜] F} {K : ℝ≥0∞} (hK : K ≠ ∞) :
    T.rademacherCotypeENorm q ≤ K ↔ ∀ (n : ℕ) (x : Fin n → E),
      ENNReal.ofReal ((∑ i : Fin n, ‖T (x i)‖ ^ q) ^ (1 / q)) ≤
        K * ENNReal.ofReal (TauCeti.rademacherSecondMoment x) :=
  rademacherCotypeENorm_def q T ▸ iSup₂_div_le_iff _ _ (fun _ _ ↦ ENNReal.ofReal_ne_top) hK

/-- Real characterization of `T.rademacherCotypeENorm q ≤ ENNReal.ofReal K` (`0 ≤ K`). -/
theorem rademacherCotypeENorm_le_ofReal_iff (q : ℝ) {T : E →L[𝕜] F} {K : ℝ}
    (hK : 0 ≤ K) : T.rademacherCotypeENorm q ≤ ENNReal.ofReal K ↔ ∀ (n : ℕ) (x : Fin n → E),
      (∑ i : Fin n, ‖T (x i)‖ ^ q) ^ (1 / q) ≤ K * TauCeti.rademacherSecondMoment x := by
  rw [rademacherCotypeENorm_le_iff q ENNReal.ofReal_ne_top]
  exact forall₂_congr fun n x ↦ by
    rw [← ENNReal.ofReal_mul hK,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK (TauCeti.rademacherSecondMoment_nonneg x))]

/-- Rademacher cotype `q` (`0 < q`) inequality for families indexed by any finite type. -/
theorem rpow_sum_map_le_rademacherCotypeENorm {q : ℝ} (hq : 0 < q) (T : E →L[𝕜] F)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → E) :
    ENNReal.ofReal ((∑ i : ι, ‖T (x i)‖ ^ q) ^ (1 / q)) ≤
      T.rademacherCotypeENorm q * ENNReal.ofReal (TauCeti.rademacherSecondMoment x) := by
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E; let e := Fintype.equivFin ι
  rcases eq_or_ne (T.rademacherCotypeENorm q) ∞ with htop | hfin
  · rw [htop]; refine ofReal_le_top_mul_of (TauCeti.rademacherSecondMoment_nonneg x)
      fun hR0 ↦ (rpow_sum_eq_zero_iff hq fun _ ↦ norm_nonneg _).2 fun i ↦ ?_
    have hx0 : ‖x i‖ = 0 :=
      le_antisymm (hR0 ▸ TauCeti.norm_le_rademacherSecondMoment x i) (norm_nonneg _)
    exact le_antisymm ((T.le_opNorm _).trans (by simp [hx0])) (norm_nonneg _)
  · have h := (rademacherCotypeENorm_le_iff q hfin).1 le_rfl (Fintype.card ι) (fun i ↦ x (e.symm i))
    rwa [show (fun i ↦ x (e.symm i)) = x ∘ e.symm from rfl,
      TauCeti.rademacherSecondMoment_comp_equiv e.symm x,
      e.symm.sum_comp (fun i ↦ ‖T (x i)‖ ^ q)] at h

/-- The extended Rademacher cotype `q` (`0 < q`) gauge dominates the extended operator norm. -/
theorem enorm_le_rademacherCotypeENorm {q : ℝ} (hq : 0 < q) (T : E →L[𝕜] F) :
    ‖T‖ₑ ≤ T.rademacherCotypeENorm q := by
  refine T.opENorm_le_bound fun x₀ ↦ ?_
  have h1 := T.rpow_sum_map_le_rademacherCotypeENorm hq (fun _ : Fin 1 ↦ x₀)
  simpa [← Real.rpow_mul (norm_nonneg _), hq.ne', rademacherSecondMoment_unique,
    ofReal_norm] using h1

/-- The zero operator has `rademacherCotypeENorm` equal to `0` (`0 < q`). -/
@[simp]
theorem rademacherCotypeENorm_zero {q : ℝ} (hq : 0 < q) :
    (0 : E →L[𝕜] F).rademacherCotypeENorm q = 0 := by
  simp [rademacherCotypeENorm_def, Real.zero_rpow hq.ne', Real.zero_rpow (inv_ne_zero hq.ne')]

/-- Absolute homogeneity of `rademacherCotypeENorm` (`0 < q`). -/
@[simp]
theorem rademacherCotypeENorm_smul {q : ℝ} (hq : 0 < q) (c : 𝕜) (T : E →L[𝕜] F) :
    (c • T).rademacherCotypeENorm q = ‖c‖ₑ * T.rademacherCotypeENorm q := by
  have hterm (n : ℕ) (x : Fin n → E) :
      ENNReal.ofReal ((∑ i : Fin n, ‖(c • T) (x i)‖ ^ q) ^ (1 / q)) =
        ‖c‖ₑ * ENNReal.ofReal ((∑ i : Fin n, ‖T (x i)‖ ^ q) ^ (1 / q)) := by
    simp_rw [show ∀ i : Fin n, ‖(c • T) (x i)‖ = ‖c‖ * ‖T (x i)‖ from fun i ↦ by
      simp [norm_smul], rpow_sum_mul_const hq (norm_nonneg c) fun i ↦ norm_nonneg (T (x i)),
      ENNReal.ofReal_mul (norm_nonneg c), ofReal_norm]
  simp only [rademacherCotypeENorm_def, hterm, mul_div_assoc, ENNReal.mul_iSup]

/-- Negation invariance of `rademacherCotypeENorm`. -/
@[simp]
theorem rademacherCotypeENorm_neg (q : ℝ) (T : E →L[𝕜] F) :
    (-T).rademacherCotypeENorm q = T.rademacherCotypeENorm q := by
  simp [rademacherCotypeENorm_def]

/-- Subadditivity of `rademacherCotypeENorm` for `1 ≤ q`. -/
theorem rademacherCotypeENorm_add_le {q : ℝ} (hq : 1 ≤ q) (S T : E →L[𝕜] F) :
    (S + T).rademacherCotypeENorm q ≤ S.rademacherCotypeENorm q + T.rademacherCotypeENorm q := by
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.2 hq⟩
  have hq_to : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal (by positivity)
  refine iSup₂_le fun n x ↦ ?_
  have hnorm (U : E →L[𝕜] F) : ‖WithLp.toLp (ENNReal.ofReal q) (fun i : Fin n ↦ U (x i))‖ =
      (∑ i : Fin n, ‖U (x i)‖ ^ q) ^ (1 / q) := by
    rw [PiLp.norm_eq_sum (p := ENNReal.ofReal q) (by rw [hq_to]; positivity), hq_to]
  have hadd : WithLp.toLp (ENNReal.ofReal q) (fun i : Fin n ↦ (S + T) (x i)) =
      WithLp.toLp (ENNReal.ofReal q) (fun i : Fin n ↦ S (x i)) +
        WithLp.toLp (ENNReal.ofReal q) (fun i : Fin n ↦ T (x i)) := by ext; simp
  have hle := norm_add_le (WithLp.toLp (ENNReal.ofReal q) (fun i : Fin n ↦ S (x i)))
    (WithLp.toLp (ENNReal.ofReal q) (fun i : Fin n ↦ T (x i)))
  rw [← hadd, hnorm (S + T), hnorm S, hnorm T] at hle
  have htri := (ENNReal.ofReal_le_ofReal hle).trans (ENNReal.ofReal_add
    (rpow_sum_nonneg _ q fun _ ↦ norm_nonneg _) (rpow_sum_nonneg _ q fun _ ↦ norm_nonneg _)).le
  refine (ENNReal.div_le_div_right htri _).trans ?_; rw [ENNReal.add_div]
  exact add_le_add (S.rpow_sum_div_rademacherSecondMoment_le_rademacherCotypeENorm q x)
    (T.rpow_sum_div_rademacherSecondMoment_le_rademacherCotypeENorm q x)

/-- Left ideal inequality for `rademacherCotypeENorm` (`0 < q`). -/
theorem rademacherCotypeENorm_comp_left_le {F₀ : Type*} [SeminormedAddCommGroup F₀]
    [NormedSpace 𝕜 F₀] {q : ℝ} (hq : 0 < q) (A : F →L[𝕜] F₀) (T : E →L[𝕜] F) :
    (A.comp T).rademacherCotypeENorm q ≤ ‖A‖ₑ * T.rademacherCotypeENorm q := by
  refine iSup₂_le fun n x ↦ (ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal <|
    rpow_sum_le_mul hq (norm_nonneg A) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
      fun i ↦ A.le_opNorm (T (x i))) _).trans ?_
  rw [ENNReal.ofReal_mul (norm_nonneg A), ofReal_norm, mul_div_assoc]; gcongr
  exact T.rpow_sum_div_rademacherSecondMoment_le_rademacherCotypeENorm q x

/-- Right ideal inequality for `rademacherCotypeENorm` (`0 < q`). -/
theorem rademacherCotypeENorm_comp_right_le {E₀ : Type*} [SeminormedAddCommGroup E₀]
    [NormedSpace 𝕜 E₀] {q : ℝ} (hq : 0 < q) (T : E →L[𝕜] F) (B : E₀ →L[𝕜] E) :
    (T.comp B).rademacherCotypeENorm q ≤ T.rademacherCotypeENorm q * ‖B‖ₑ := by
  rcases eq_or_ne (T.rademacherCotypeENorm q) ∞ with hT | hT
  · rcases eq_or_ne ‖B‖ₑ 0 with hB | hB
    · suffices (T.comp B).rademacherCotypeENorm q = 0 by simp [this]
      refine le_antisymm ((rademacherCotypeENorm_le_iff q ENNReal.zero_ne_top).2 fun n x ↦ ?_)
        bot_le
      rw [(rpow_sum_eq_zero_iff hq fun _ ↦ norm_nonneg _).2 fun i ↦
        norm_comp_eq_zero_of_enorm_eq_zero T hB (x i), ENNReal.ofReal_zero, zero_mul]
    · simp [hT, ENNReal.top_mul hB]
  · rw [rademacherCotypeENorm_le_iff q (ENNReal.mul_ne_top hT eNorm_ne_top)]; intro n x
    refine (T.rpow_sum_map_le_rademacherCotypeENorm hq (fun i ↦ B (x i))).trans ?_
    rw [mul_assoc, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg B)]
    exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
      (TauCeti.rademacherSecondMoment_map_le B B.le_opNorm x)) bot_le

/-- Two-sided operator-ideal inequality for `rademacherCotypeENorm` (`0 < q`). -/
theorem rademacherCotypeENorm_comp_comp_le {E₀ F₀ : Type*} [SeminormedAddCommGroup E₀]
    [NormedSpace 𝕜 E₀] [SeminormedAddCommGroup F₀] [NormedSpace 𝕜 F₀] {q : ℝ} (hq : 0 < q)
    (A : F →L[𝕜] F₀) (T : E →L[𝕜] F) (B : E₀ →L[𝕜] E) :
    (A.comp (T.comp B)).rademacherCotypeENorm q ≤ ‖A‖ₑ * T.rademacherCotypeENorm q * ‖B‖ₑ :=
  (rademacherCotypeENorm_comp_left_le hq A (T.comp B)).trans <| (mul_le_mul_of_nonneg_left
    (rademacherCotypeENorm_comp_right_le hq T B) bot_le).trans_eq (mul_assoc _ _ _).symm

/-- Cross-norm identity on rank-one operators `φ.smulRight y` for `2 ≤ q`. -/
@[simp]
theorem rademacherCotypeENorm_smulRight {q : ℝ} (hq : 2 ≤ q) (φ : StrongDual 𝕜 E) (y : F) :
    (φ.smulRight y).rademacherCotypeENorm q = ‖φ‖ₑ * ‖y‖ₑ := by
  have hq0 : 0 < q := two_pos.trans_le hq
  refine le_antisymm ?_ ?_; swap
  · rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg φ),
      ← norm_smulRight_apply, ofReal_norm]; exact enorm_le_rademacherCotypeENorm hq0 _
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg φ),
    rademacherCotypeENorm_le_ofReal_iff q (mul_nonneg (norm_nonneg φ) (norm_nonneg y))]
  intro n x
  simp_rw [show ∀ i : Fin n, ‖(φ.smulRight y) (x i)‖ = ‖y‖ * ‖φ (x i)‖ from fun i ↦ by
      simp [norm_smul, mul_comm],
    rpow_sum_mul_const hq0 (norm_nonneg y) fun i ↦ norm_nonneg (φ (x i))]
  have hR2 : (∑ i : Fin n, ‖φ (x i)‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
      TauCeti.rademacherSecondMoment (fun i ↦ φ (x i)) := by
    rw [TauCeti.rademacherSecondMoment_eq_norm_toLp_two 𝕜,
      PiLp.norm_eq_sum (p := 2) (by norm_num), ENNReal.toReal_ofNat]
  have hφ := ((rpow_sum_mono_exponent zero_lt_two hq fun i ↦ norm_nonneg (φ (x i))).trans_eq
    hR2).trans (TauCeti.rademacherSecondMoment_map_le φ φ.le_opNorm x)
  exact (mul_le_mul_of_nonneg_left hφ (norm_nonneg y)).trans_eq (by ring)

/-- Lower semicontinuity of `rademacherCotypeENorm q` (`0 < q`) in the operator-norm
topology. -/
theorem lowerSemicontinuous_rademacherCotypeENorm {q : ℝ} (hq : 0 < q) :
    LowerSemicontinuous (rademacherCotypeENorm q : (E →L[𝕜] F) → ℝ≥0∞) :=
  lowerSemicontinuous_of_le_iff_continuous (α := ℕ) (β := fun n ↦ Fin n → E)
    (rademacherCotypeENorm q) (fun n x T ↦ (∑ i : Fin n, ‖T (x i)‖ ^ q) ^ (1 / q))
    (fun _ x ↦ TauCeti.rademacherSecondMoment x)
    (fun _ x ↦ (continuous_finsetSum Finset.univ fun i _ ↦ ((ContinuousLinearMap.apply 𝕜 F
      (x i)).continuous.norm).rpow_const fun _ ↦ Or.inr hq.le).rpow_const fun _ ↦
        Or.inr (by positivity))
    (fun _ x ↦ TauCeti.rademacherSecondMoment_nonneg x)
    (fun c hc T ↦ rademacherCotypeENorm_le_iff q hc)

/-- Antitonicity in the exponent: `T.rademacherCotypeENorm q₂ ≤ T.rademacherCotypeENorm q₁` for
`0 < q₁ ≤ q₂`. -/
theorem rademacherCotypeENorm_anti_exp {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂)
    (T : E →L[𝕜] F) : T.rademacherCotypeENorm q₂ ≤ T.rademacherCotypeENorm q₁ :=
  iSup₂_le fun _ x ↦ (ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal
    (rpow_sum_mono_exponent hq₁ hq fun i ↦ norm_nonneg (T (x i)))) _).trans
    (T.rpow_sum_div_rademacherSecondMoment_le_rademacherCotypeENorm q₁ x)

/-- When the domain is a Hilbert space over `ℝ` or `ℂ`, `T.rademacherCotypeENorm 2 = ‖T‖ₑ`. -/
theorem rademacherCotypeENorm_two_eq_enorm_of_innerProductSpace {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (T : H →L[𝕜] F) :
    T.rademacherCotypeENorm 2 = ‖T‖ₑ := by
  refine le_antisymm ?_ (enorm_le_rademacherCotypeENorm zero_lt_two T)
  rw [← ofReal_norm, rademacherCotypeENorm_le_ofReal_iff 2 (norm_nonneg T)]; intro n x
  rw [TauCeti.rademacherSecondMoment_eq_norm_toLp_two 𝕜,
    PiLp.norm_eq_sum (p := 2) (by norm_num), ENNReal.toReal_ofNat]
  exact rpow_sum_le_mul zero_lt_two (norm_nonneg T) (fun i ↦ norm_nonneg (T (x i)))
    (fun i ↦ norm_nonneg (x i)) fun i ↦ T.le_opNorm (x i)

/-- Bridge to `TauCeti.HasCotype` on `ContinuousLinearMap.id 𝕜 E` (`0 < q`). -/
theorem rademacherCotypeENorm_id_le_iff_hasCotype {q : ℝ} (hq : 0 < q) (C : ℝ≥0) :
    (ContinuousLinearMap.id 𝕜 E).rademacherCotypeENorm q ≤ (C : ℝ≥0∞) ↔
      TauCeti.HasCotype E (ENNReal.ofReal q) C := by
  rw [ENNReal.coe_nnreal_eq, rademacherCotypeENorm_le_ofReal_iff q C.coe_nonneg,
    TauCeti.hasCotype_iff]
  refine forall₂_congr fun n x ↦ ?_; have hto : (ENNReal.ofReal q).toReal = q :=
    ENNReal.toReal_ofReal hq.le
  rw [PiLp.norm_eq_sum (p := ENNReal.ofReal q) (by rwa [hto]), hto]; rfl

/-- Domain cotype bound:
`TauCeti.HasCotype E (ofReal q) C → T.rademacherCotypeENorm q ≤ ‖T‖ₑ * C`. -/
theorem rademacherCotypeENorm_le_of_hasCotype_dom {q : ℝ} (hq : 0 < q) {C : ℝ≥0}
    (hE : TauCeti.HasCotype E (ENNReal.ofReal q) C) (T : E →L[𝕜] F) :
    T.rademacherCotypeENorm q ≤ ‖T‖ₑ * C := by
  simpa only [comp_id] using (rademacherCotypeENorm_comp_left_le hq T (.id 𝕜 E)).trans
    (mul_le_mul_of_nonneg_left ((rademacherCotypeENorm_id_le_iff_hasCotype hq C).2 hE) bot_le)

/-- Codomain cotype bound:
`TauCeti.HasCotype F (ofReal q) C → T.rademacherCotypeENorm q ≤ C * ‖T‖ₑ`. -/
theorem rademacherCotypeENorm_le_of_hasCotype_cod {q : ℝ} (hq : 0 < q) {C : ℝ≥0}
    (hF : TauCeti.HasCotype F (ENNReal.ofReal q) C) (T : E →L[𝕜] F) :
    T.rademacherCotypeENorm q ≤ C * ‖T‖ₑ := by
  simpa only [id_comp] using (rademacherCotypeENorm_comp_right_le hq (.id 𝕜 F) T).trans
    (mul_le_mul_of_nonneg_right ((rademacherCotypeENorm_id_le_iff_hasCotype hq C).2 hF) bot_le)

end CotypeENorm

section CotypeENormNormed

variable {𝕜 : Type u} [RCLike 𝕜] {E : Type v} {F : Type w}
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- For separated `F`, `rademacherCotypeENorm q` (`0 < q`) vanishes only on the zero operator. -/
@[simp]
theorem rademacherCotypeENorm_eq_zero_iff {q : ℝ} (hq : 0 < q) {T : E →L[𝕜] F} :
    T.rademacherCotypeENorm q = 0 ↔ T = 0 :=
  ⟨fun h ↦ eq_zero_of_enorm_le_zero ((T.enorm_le_rademacherCotypeENorm hq).trans_eq h),
    fun h ↦ by rw [h, rademacherCotypeENorm_zero hq]⟩

/-- Every nonzero bounded operator over `ℝ` or `ℂ` has `rademacherCotypeENorm q = ∞` for
`0 < q < 2`. -/
theorem rademacherCotypeENorm_eq_top_of_lt_two {q : ℝ} (hq0 : 0 < q) (hq2 : q < 2)
    {T : E →L[𝕜] F} (hT : T ≠ 0) : T.rademacherCotypeENorm q = ∞ := by
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  obtain ⟨x₀, hTx₀_pos, hx₀_pos⟩ := exists_pos_norm_map_of_ne_zero hT
  refine iSup_eq_top_of_rpow_witness hTx₀_pos hx₀_pos
    (by rw [sub_pos, one_div_lt_one_div two_pos hq0]; exact hq2) _ fun m ↦ ?_
  refine (ofReal_rpow_witness_le_div (norm_nonneg (T x₀)) hx₀_pos).trans ?_
  rw [← rpow_sum_const_real m hq0 (norm_nonneg (T x₀)),
    ← show TauCeti.rademacherSecondMoment (fun _ : Fin (m + 1) ↦ x₀) =
      ((m + 1 : ℝ) ^ (1 / 2 : ℝ)) * ‖x₀‖ from by
    simpa [Real.sqrt_eq_rpow] using TauCeti.rademacherSecondMoment_const (ι := Fin (m + 1)) x₀]
  exact T.rpow_sum_div_rademacherSecondMoment_le_rademacherCotypeENorm q (fun _ ↦ x₀)

end CotypeENormNormed

end ContinuousLinearMap

namespace NormedSpace.BanachOperatorIdeal

open ContinuousLinearMap in
/-- Pietsch's Banach operator ideal `𝔗_p` of Rademacher type `p` operators (`1 ≤ p ≤ 2`). -/
def rademacherType (𝕜 : Type u) [RCLike 𝕜] {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    BanachOperatorIdeal.{u, v} 𝕜 :=
  ofLowerSemicontinuous (fun T ↦ T.rademacherTypeENorm p) (rademacherTypeENorm_add_le p)
    (rademacherTypeENorm_smul p) (enorm_le_rademacherTypeENorm (zero_lt_one.trans_le hp1))
    (rademacherTypeENorm_smulRight (zero_lt_one.trans_le hp1) hp2)
    (rademacherTypeENorm_comp_comp_le (zero_lt_one.trans_le hp1))
    (fun _ _ _ _ _ _ _ _ ↦ lowerSemicontinuous_rademacherTypeENorm p)

/-- Gauge evaluation of `rademacherType`. -/
@[simp]
theorem rademacherType_enorm {𝕜 : Type u} [RCLike 𝕜] {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    {E F : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] (T : E →L[𝕜] F) :
    (rademacherType.{u, v} 𝕜 hp1 hp2).enorm T = T.rademacherTypeENorm p := by
  rw [rademacherType, ofLowerSemicontinuous_enorm]

open ContinuousLinearMap in
/-- Pietsch's Banach operator ideal `ℭ_q` of Rademacher cotype `q` operators (`2 ≤ q`). -/
def rademacherCotype (𝕜 : Type u) [RCLike 𝕜] {q : ℝ} (hq2 : 2 ≤ q) :
    BanachOperatorIdeal.{u, v} 𝕜 :=
  ofLowerSemicontinuous (fun T ↦ T.rademacherCotypeENorm q)
    (rademacherCotypeENorm_add_le (one_le_two.trans hq2))
    (rademacherCotypeENorm_smul (two_pos.trans_le hq2))
    (enorm_le_rademacherCotypeENorm (two_pos.trans_le hq2)) (rademacherCotypeENorm_smulRight hq2)
    (rademacherCotypeENorm_comp_comp_le (two_pos.trans_le hq2))
    (fun _ _ _ _ _ _ _ _ ↦ lowerSemicontinuous_rademacherCotypeENorm (two_pos.trans_le hq2))

/-- Gauge evaluation of `rademacherCotype`. -/
@[simp]
theorem rademacherCotype_enorm {𝕜 : Type u} [RCLike 𝕜] {q : ℝ} (hq2 : 2 ≤ q)
    {E F : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] (T : E →L[𝕜] F) :
    (rademacherCotype.{u, v} 𝕜 hq2).enorm T = T.rademacherCotypeENorm q := by
  rw [rademacherCotype, ofLowerSemicontinuous_enorm]

end NormedSpace.BanachOperatorIdeal

/-! ### 3. CLT Gaussian Moment Bridge and Kwapień–Maurey Factorization -/

section CLTBridge

private def uniformFinMeasure (α : Type*) [Fintype α] [MeasurableSpace α] : Measure α :=
  (Fintype.card α : ℝ≥0∞)⁻¹ • Measure.count

private instance instIsProbabilityMeasureUniformFinMeasure (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] :
    IsProbabilityMeasure (uniformFinMeasure α) := ⟨by
  rw [uniformFinMeasure, smul_apply, smul_eq_mul, Measure.count_apply .univ, Set.encard_univ,
    ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe, ENNReal.inv_mul_cancel
      (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]⟩

private lemma integral_uniformFinMeasure_real {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (f : α → ℝ) :
    ∫ a, f a ∂uniformFinMeasure α = 𝔼 a : α, f a := by
  rw [integral_fintype .of_finite, Fintype.expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by
    simp [Measure.real, uniformFinMeasure, smul_apply,
      Measure.count_apply (measurableSet_singleton a)]

private lemma measurable_finProd_eval (m N : ℕ) [MeasurableSpace (Fin N → ℤˣ)]
    [DiscreteMeasurableSpace (Fin N → ℤˣ)] [MeasurableSpace (Fin m × Fin N → ℤˣ)] :
    Measurable (fun (ω : ℕ → Fin N → ℤˣ) (p : Fin m × Fin N) ↦ ω p.1.1 p.2) := by
  intro s _; rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  refine s.toFinite.measurableSet_biUnion fun δ _ ↦ ?_
  rw [show (fun (ω : ℕ → Fin N → ℤˣ) (p : Fin m × Fin N) ↦ ω p.1.1 p.2) ⁻¹' {δ} =
      ⋂ p : Fin m × Fin N, (fun ω : ℕ → Fin N → ℤˣ ↦ ω p.1.1) ⁻¹'
        {v : Fin N → ℤˣ | v p.2 = δ p} from by ext ω; simp [funext_iff]]
  exact MeasurableSet.iInter fun p ↦ (measurable_pi_apply p.1.1) MeasurableSet.of_discrete

private lemma infinitePi_map_finProd_eq_uniform {m N : ℕ}
    [MeasurableSpace (Fin N → ℤˣ)] [DiscreteMeasurableSpace (Fin N → ℤˣ)]
    [MeasurableSpace (Fin m × Fin N → ℤˣ)] [DiscreteMeasurableSpace (Fin m × Fin N → ℤˣ)] :
    (Measure.infinitePi (fun _ : ℕ ↦ uniformFinMeasure (Fin N → ℤˣ))).map
        (fun ω : ℕ → Fin N → ℤˣ ↦ fun p : Fin m × Fin N ↦ ω p.1.1 p.2) =
      uniformFinMeasure (Fin m × Fin N → ℤˣ) := by
  refine Measure.ext_of_singleton fun δ ↦ ?_
  rw [Measure.map_apply (measurable_finProd_eval m N) (measurableSet_singleton δ)]
  let t : ℕ → Set (Fin N → ℤˣ) := fun k ↦ if hk : k < m then {fun i ↦ δ (⟨k, hk⟩, i)} else univ
  have hpre : (fun (ω : ℕ → Fin N → ℤˣ) (p : Fin m × Fin N) ↦ ω p.1.1 p.2) ⁻¹' {δ} =
      (Finset.range m : Set ℕ).pi t := by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.mem_coe,
      Finset.mem_range, funext_iff, t]
    exact ⟨fun h k hk ↦ by rw [dite_eq_left hk]; exact funext fun i ↦ h (⟨k, hk⟩, i),
      fun h ⟨⟨k, hk⟩, i⟩ ↦ congrFun (by simpa [t, hk] using h k hk) i⟩
  rw [hpre, Measure.infinitePi_pi _ fun _ _ ↦ MeasurableSet.of_discrete,
    Finset.prod_congr rfl fun k hk ↦ show uniformFinMeasure (Fin N → ℤˣ) (t k) =
      (2 ^ N : ℝ≥0∞)⁻¹ by simp [t, Finset.mem_range.1 hk, uniformFinMeasure, smul_apply,
        Measure.count_apply MeasurableSet.of_discrete, Fintype.card_units_int],
    Finset.prod_const, Finset.card_range, uniformFinMeasure, smul_apply, smul_eq_mul,
    Measure.count_apply (measurableSet_singleton δ), Set.encard_singleton, ENat.toENNReal_one,
    mul_one, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_units_int, ← ENNReal.inv_pow, ← pow_mul, mul_comm N m]; norm_cast

private def scaledRad (m : ℕ) {N : ℕ} (i : Fin N) (ω : ℕ → Fin N → ℤˣ) : ℝ :=
  (√(m : ℝ))⁻¹ * ∑ k ∈ Finset.range m, ((ω k i : ℤ) : ℝ)

private lemma abs_unit_cast_real (u : ℤˣ) : |((u : ℤ) : ℝ)| = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num

private lemma abs_scaledRad_le (m : ℕ) {N : ℕ} (i : Fin N) (ω : ℕ → Fin N → ℤˣ) :
    |scaledRad m i ω| ≤ (√(m : ℝ))⁻¹ * m := by
  rw [scaledRad, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left
    ((Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_unit_cast_real])) (by positivity)

private lemma clt_rademacher_fourth_moment_bound {N : ℕ}
    [MeasurableSpace (Fin N → ℤˣ)] [DiscreteMeasurableSpace (Fin N → ℤˣ)]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (z : Fin N → Y) {m : ℕ} (hm : 1 ≤ m) :
    ∫ ω : ℕ → Fin N → ℤˣ, (‖∑ i : Fin N, scaledRad m i ω • z i‖ ^ 2) ^ 2
      ∂Measure.infinitePi (fun _ : ℕ ↦ uniformFinMeasure (Fin N → ℤˣ)) ≤
      3 * (N : ℝ) ^ 3 * ∑ i : Fin N, ‖z i‖ ^ 4 := by
  let _ : MeasurableSpace (Fin m × Fin N → ℤˣ) := ⊤
  have : DiscreteMeasurableSpace (Fin m × Fin N → ℤˣ) := ⟨fun _ ↦ trivial⟩
  let P := Measure.infinitePi (fun _ : ℕ ↦ uniformFinMeasure (Fin N → ℤˣ))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hint_coord (i : Fin N) : ∫ ω, (scaledRad m i ω) ^ 4 ∂P ≤ 3 := by
    have h4 : ∫ ω, (∑ k ∈ Finset.range m, ((ω k i : ℤ) : ℝ)) ^ 4 ∂P ≤ 3 * (m : ℝ) ^ 2 := by
      simp_rw [show ∀ ω : ℕ → Fin N → ℤˣ, ∑ k ∈ Finset.range m, ((ω k i : ℤ) : ℝ) =
        ∑ p : Fin m × Fin N, ((ω p.1.1 p.2 : ℤ) : ℝ) * (if p.2 = i then (1 : ℝ) else 0) from
        fun ω ↦ by
          rw [← Fin.sum_univ_eq_sum_range _ m, Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun _ _ ↦ by simp]
      rw [← integral_map (f := fun δ : Fin m × Fin N → ℤˣ ↦ (∑ p, ((δ p : ℤ) : ℝ) *
          (if p.2 = i then (1 : ℝ) else 0)) ^ 4) (measurable_finProd_eval m N).aemeasurable
        Measurable.of_discrete.aestronglyMeasurable, infinitePi_map_finProd_eq_uniform,
        integral_uniformFinMeasure_real]
      refine (TauCeti.expect_sum_units_smul_pow_four_le _).trans_eq ?_
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
      simp [Real.norm_eq_abs]
    simp_rw [scaledRad, mul_pow, integral_const_mul]
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
    rw [inv_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hm_pos.le]
    field_simp [hm_pos.ne']
  have hpt (ω : ℕ → Fin N → ℤˣ) : (‖∑ i : Fin N, scaledRad m i ω • z i‖ ^ 2) ^ 2 ≤
      (N : ℝ) ^ 3 * ∑ i : Fin N, ‖z i‖ ^ 4 * (scaledRad m i ω) ^ 4 := by
    have hcs (g : Fin N → ℝ) : (∑ i : Fin N, g i) ^ 2 ≤ (N : ℝ) * ∑ i : Fin N, g i ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := g)
    have h1 : ‖∑ i : Fin N, scaledRad m i ω • z i‖ ≤ ∑ i : Fin N, |scaledRad m i ω| * ‖z i‖ :=
      (norm_sum_le _ _).trans_eq <| Finset.sum_congr rfl fun i _ ↦ by simp [norm_smul]
    refine (pow_le_pow_left₀ (sq_nonneg _) ((pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
      (hcs _)) 2).trans ?_
    rw [mul_pow]; refine (mul_le_mul_of_nonneg_left (hcs _) (sq_nonneg _)).trans_eq ?_
    rw [← mul_assoc, ← pow_succ]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← pow_mul, mul_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]; ring
  have hmeas (i : Fin N) : Measurable (fun ω ↦ scaledRad m i ω) :=
    Measurable.const_mul (Finset.measurable_sum _ fun k _ ↦ (Measurable.of_discrete
      (f := fun x : Fin N → ℤˣ ↦ ((x i : ℤ) : ℝ))).comp (measurable_pi_apply k)) _
  have hint_fn (i : Fin N) : Integrable (fun ω ↦ (scaledRad m i ω) ^ 4) P :=
    Integrable.of_bound ((hmeas i).pow_const 4).aestronglyMeasurable (((√(m : ℝ))⁻¹ * m) ^ 4)
      (.of_forall fun ω ↦ ((Real.norm_eq_abs _).trans (abs_pow _ 4)).trans_le
        (pow_le_pow_left₀ (abs_nonneg _) (abs_scaledRad_le m i ω) 4))
  have hint_lhs : Integrable (fun ω ↦ (‖∑ i : Fin N, scaledRad m i ω • z i‖ ^ 2) ^ 2) P :=
    (Integrable.const_mul (MeasureTheory.integrable_finsetSum _ fun i _ ↦
      (hint_fn i).const_mul _) ((N : ℝ) ^ 3)).mono' (((Finset.stronglyMeasurable_fun_sum
        Finset.univ fun i _ ↦ (hmeas i).stronglyMeasurable.smul_const (z i)).norm.pow 2).pow
          2).aestronglyMeasurable
      (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ω)
  refine (integral_mono hint_lhs ((MeasureTheory.integrable_finsetSum _ fun i _ ↦
    (hint_fn i).const_mul _).const_mul _) hpt).trans ?_
  rw [integral_const_mul, MeasureTheory.integral_finsetSum _ fun i _ ↦ (hint_fn i).const_mul _]
  simp_rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (hint_coord i) (by positivity)) (by positivity)).trans_eq (by rw [← Finset.sum_mul]; ring)

private lemma tendsto_integral_of_trunc_fourth {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] [MeasurableSpace Ω'] {γ : Measure Ω'}
    {Y : ℕ → Ω → ℝ} {F : Ω' → ℝ} (hnn : ∀ m ω, 0 ≤ Y m ω) (hFnn : ∀ v, 0 ≤ F v)
    (hF_int : Integrable F γ) (hY_int : ∀ m, Integrable (Y m) P)
    (hYsq_int : ∀ m, Integrable (fun ω ↦ (Y m ω) ^ 2) P) (hF_meas : Measurable F)
    (hY_meas : ∀ m, Measurable (Y m)) (htrunc : ∀ R : ℝ, 0 < R →
      Tendsto (fun m ↦ ∫ ω, min (Y m ω) R ∂P) atTop (𝓝 (∫ v, min (F v) R ∂γ)))
    {C₄ : ℝ} (hC₄ : ∀ m ≥ 1, ∫ ω, (Y m ω) ^ 2 ∂P ≤ C₄) :
    Tendsto (fun m ↦ ∫ ω, Y m ω ∂P) atTop (𝓝 (∫ v, F v ∂γ)) := by
  have hdom : Tendsto (fun R : ℕ ↦ ∫ v, min (F v) (R : ℝ) ∂γ) atTop (𝓝 (∫ v, F v ∂γ)) :=
    tendsto_integral_of_dominated_convergence F (fun _ ↦
      (hF_meas.min measurable_const).aestronglyMeasurable) hF_int (fun _ ↦ .of_forall fun v ↦ by
        rw [Real.norm_of_nonneg (le_min (hFnn v) (Nat.cast_nonneg _))]; exact min_le_left _ _)
      (.of_forall fun v ↦ tendsto_const_nhds.congr' <| by
        obtain ⟨R₀, hR₀⟩ := exists_nat_ge (F v); filter_upwards [eventually_ge_atTop R₀]
          with R hR; exact (min_eq_left (hR₀.trans (Nat.cast_le.2 hR))).symm)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.1 hdom (ε / 3) (by positivity)
  obtain ⟨R₁, hR₁⟩ := exists_nat_gt ((3 * (max C₄ 0 + 1)) / ε)
  let R := max 1 (max R₀ R₁); have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  have hR_tail : |∫ v, min (F v) (R : ℝ) ∂γ - ∫ v, F v ∂γ| < ε / 3 := by
    simpa [Real.dist_eq] using hR₀ R ((le_max_left R₀ R₁).trans (le_max_right 1 _))
  have hC₄_div : C₄ / (R : ℝ) < ε / 3 := by
    have hR1_lt := hR₁.trans_le (Nat.cast_le.2 ((le_max_right R₀ R₁).trans (le_max_right 1 _)))
    rw [div_lt_iff₀ hR_pos, mul_comm (ε / 3)]
    have h3 : (3 * (max C₄ 0 + 1) / ε) * (ε / 3) = max C₄ 0 + 1 := by field_simp [hε.ne']
    linarith [le_max_left C₄ 0, mul_lt_mul_of_pos_right hR1_lt (show 0 < ε / 3 by positivity)]
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 (htrunc (R : ℝ) hR_pos) (ε / 3) (by positivity)
  refine ⟨max 1 M, fun m hm ↦ ?_⟩
  have htrunc_int : Integrable (fun ω ↦ min (Y m ω) (R : ℝ)) P := Integrable.of_bound
    ((hY_meas m).min measurable_const).aestronglyMeasurable (R : ℝ) (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (le_min (hnn m ω) hR_pos.le)]; exact min_le_right _ _)
  have htail_m : |∫ ω, Y m ω ∂P - ∫ ω, min (Y m ω) (R : ℝ) ∂P| ≤ C₄ / (R : ℝ) := by
    rw [← integral_sub (hY_int m) htrunc_int,
      abs_of_nonneg (integral_nonneg fun ω ↦ sub_nonneg.2 (min_le_left _ _))]
    refine (integral_mono ((hY_int m).sub htrunc_int) ((hYsq_int m).div_const _)
      fun ω ↦ ?_).trans ((integral_div _ _).le.trans (div_le_div_of_nonneg_right
        (hC₄ m ((le_max_left _ _).trans hm)) hR_pos.le))
    rw [Pi.sub_apply]; rcases le_or_gt (Y m ω) (R : ℝ) with hle | hlt
    · rw [min_eq_left hle, sub_self]; positivity
    · rw [min_eq_right hlt.le, le_div_iff₀ hR_pos]; nlinarith [hnn m ω]
  have hmid : |∫ ω, min (Y m ω) (R : ℝ) ∂P - ∫ v, min (F v) (R : ℝ) ∂γ| < ε / 3 := by
    simpa [Real.dist_eq] using hM m ((le_max_right _ _).trans hm)
  rw [Real.dist_eq]; linarith [abs_sub_le (∫ ω, Y m ω ∂P) (∫ ω, min (Y m ω) (R : ℝ) ∂P)
    (∫ v, min (F v) (R : ℝ) ∂γ), abs_sub_le (∫ ω, Y m ω ∂P) (∫ v, min (F v) (R : ℝ) ∂γ)
    (∫ v, F v ∂γ)]

private def unitSignsToEuclidean {N : ℕ} (x : Fin N → ℤˣ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i : Fin N ↦ ((x i : ℤ) : ℝ))

private lemma memLp_unitSignsToEuclidean (N : ℕ) [MeasurableSpace (Fin N → ℤˣ)]
    [DiscreteMeasurableSpace (Fin N → ℤˣ)] :
    MemLp (fun ω : ℕ → Fin N → ℤˣ ↦ unitSignsToEuclidean (ω 0)) 2
      (Measure.infinitePi fun _ : ℕ ↦ uniformFinMeasure (Fin N → ℤˣ)) :=
  MemLp.of_bound ((Measurable.of_discrete (f := unitSignsToEuclidean)).comp
    (measurable_pi_apply 0)).aestronglyMeasurable √(N : ℝ) (.of_forall fun ω ↦
      Real.le_sqrt_of_sq_le ((EuclideanSpace.norm_sq_eq _).trans_le
        (by simp [unitSignsToEuclidean, abs_unit_cast_real])))

private lemma integral_eval_uniformInfinitePi (N : ℕ) [MeasurableSpace (Fin N → ℤˣ)]
    [DiscreteMeasurableSpace (Fin N → ℤˣ)] (φ : (Fin N → ℤˣ) → ℝ) :
    ∫ ω : ℕ → Fin N → ℤˣ, φ (ω 0)
      ∂(Measure.infinitePi fun _ : ℕ ↦ uniformFinMeasure (Fin N → ℤˣ)) = 𝔼 ε : Fin N → ℤˣ, φ ε := by
  have hmap : ∫ ε : Fin N → ℤˣ, φ ε
      ∂((Measure.infinitePi fun _ : ℕ ↦ uniformFinMeasure (Fin N → ℤˣ)).map (fun ω ↦ ω 0)) =
      ∫ ω : ℕ → Fin N → ℤˣ, φ (ω 0)
        ∂(Measure.infinitePi fun _ : ℕ ↦ uniformFinMeasure (Fin N → ℤˣ)) :=
    integral_map (measurable_pi_apply 0).aemeasurable Measurable.of_discrete.aestronglyMeasurable
  rw [Measure.infinitePi_map_eval, integral_uniformFinMeasure_real] at hmap; exact hmap.symm

private lemma integral_unitSigns_coord (N : ℕ) [MeasurableSpace (Fin N → ℤˣ)]
    [DiscreteMeasurableSpace (Fin N → ℤˣ)] (i : Fin N) :
    ∫ ω : ℕ → Fin N → ℤˣ, unitSignsToEuclidean (ω 0) i
      ∂(Measure.infinitePi fun _ : ℕ ↦ uniformFinMeasure (Fin N → ℤˣ)) = 0 := by
  have hflip := Fintype.expect_equiv (Equiv.mulLeft (-1 : Fin N → ℤˣ))
    (fun ε ↦ ((((-1 : Fin N → ℤˣ) * ε) i : ℤ) : ℝ)) (fun ε ↦ ((ε i : ℤ) : ℝ)) fun _ ↦ rfl
  simp only [Pi.mul_apply, Pi.neg_apply, Pi.one_apply, Units.val_neg, neg_mul, one_mul,
    Int.cast_neg, Finset.expect_neg_distrib] at hflip
  dsimp only [unitSignsToEuclidean]
  linarith [integral_eval_uniformInfinitePi N (fun ε ↦ ((ε i : ℤ) : ℝ))]

private lemma covMatrix_unitSigns (N : ℕ) [MeasurableSpace (Fin N → ℤˣ)]
    [DiscreteMeasurableSpace (Fin N → ℤˣ)] :
    TauCeti.covMatrix ((Measure.infinitePi fun _ : ℕ ↦ uniformFinMeasure (Fin N → ℤˣ)).map
      fun ω ↦ unitSignsToEuclidean (ω 0)) = 1 := by
  have hcoord (j : Fin N) : MemLp (fun ω : ℕ → Fin N → ℤˣ ↦ unitSignsToEuclidean (ω 0) j) 2
      (Measure.infinitePi fun _ : ℕ ↦ uniformFinMeasure (Fin N → ℤˣ)) :=
    MemLp.of_bound ((Measurable.of_discrete (f := fun x : Fin N → ℤˣ ↦ ((x j : ℤ) : ℝ))).comp
      (measurable_pi_apply 0)).aestronglyMeasurable 1 (.of_forall fun ω ↦ by
        simp [unitSignsToEuclidean, Real.norm_eq_abs, abs_unit_cast_real])
  ext a b; rw [ProbabilityTheory.covMatrix_map_apply (memLp_unitSignsToEuclidean N) a b,
    ProbabilityTheory.covariance_eq_sub (hcoord a) (hcoord b), integral_unitSigns_coord N a,
    integral_unitSigns_coord N b, mul_zero, sub_zero]
  dsimp only [unitSignsToEuclidean]
  simpa [Pi.mul_apply, Matrix.one_apply, TauCeti.expect_units_apply_mul_apply a b] using
    integral_eval_uniformInfinitePi N (fun ε ↦ ((ε a : ℤ) : ℝ) * ((ε b : ℤ) : ℝ))

private lemma clt_unitSigns_tendstoInDistribution (N : ℕ) [MeasurableSpace (Fin N → ℤˣ)]
    [DiscreteMeasurableSpace (Fin N → ℤˣ)] :
    TendstoInDistribution (fun (m : ℕ) (ω : ℕ → Fin N → ℤˣ) ↦
        (√(m : ℝ))⁻¹ • ∑ k ∈ Finset.range m, unitSignsToEuclidean (ω k))
      atTop (id : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      (fun _ ↦ Measure.infinitePi fun _ : ℕ ↦ uniformFinMeasure (Fin N → ℤˣ))
      (stdGaussian (EuclideanSpace ℝ (Fin N))) := by
  have hX_meas : Measurable (unitSignsToEuclidean (N := N)) := Measurable.of_discrete
  have hmean : ∫ ω : ℕ → Fin N → ℤˣ, unitSignsToEuclidean (ω 0)
      ∂(Measure.infinitePi fun _ : ℕ ↦ uniformFinMeasure (Fin N → ℤˣ)) = 0 := by
    ext i; simpa [EuclideanSpace.proj, PiLp.proj_apply, integral_unitSigns_coord N i] using
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) i).integral_comp_comm
        ((memLp_unitSignsToEuclidean N).integrable one_le_two)).symm
  have hZ : HasLaw (id : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      (multivariateGaussian 0 (TauCeti.covMatrix
        ((Measure.infinitePi fun _ : ℕ ↦ uniformFinMeasure (Fin N → ℤˣ)).map
          fun ω ↦ unitSignsToEuclidean (ω 0)))) (stdGaussian (EuclideanSpace ℝ (Fin N))) := by
    rw [covMatrix_unitSigns N, multivariateGaussian_zero_one]; exact HasLaw.id
  have hclt := ProbabilityTheory.tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    ((TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : ℕ ↦ uniformFinMeasure (Fin N → ℤˣ))).comp (fun _ ↦ unitSignsToEuclidean)
      fun _ ↦ hX_meas) (fun k ↦ (Measure.identDistrib_eval_infinitePi
      (uniformFinMeasure (Fin N → ℤˣ)) k 0).comp hX_meas) (memLp_unitSignsToEuclidean N) hZ
  have hfn : (fun (n : ℕ) (ω : ℕ → Fin N → ℤˣ) ↦ (√(n : ℝ))⁻¹ •
      (∑ k ∈ Finset.range n, (unitSignsToEuclidean ∘ fun x ↦ x k) ω - (n : ℝ) •
        ∫ ω' : ℕ → Fin N → ℤˣ, (unitSignsToEuclidean ∘ fun x ↦ x 0) ω'
          ∂(Measure.infinitePi fun _ : ℕ ↦ uniformFinMeasure (Fin N → ℤˣ)))) =
      fun (m : ℕ) (ω : ℕ → Fin N → ℤˣ) ↦
        (√(m : ℝ))⁻¹ • ∑ k ∈ Finset.range m, unitSignsToEuclidean (ω k) := by
    ext n ω i; simp [hmean]
  rwa [hfn] at hclt

private lemma tendsto_integral_inv_sqrt_rademacher_sq_eq_gaussianSecondMoment_sq {N : ℕ}
    [MeasurableSpace (Fin N → ℤˣ)] [DiscreteMeasurableSpace (Fin N → ℤˣ)]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (z : Fin N → Y) :
    Tendsto (fun m : ℕ ↦ ∫ ω : ℕ → Fin N → ℤˣ, ‖∑ i : Fin N, scaledRad m i ω • z i‖ ^ 2
        ∂Measure.infinitePi (fun _ : ℕ ↦ uniformFinMeasure (Fin N → ℤˣ)))
      atTop (𝓝 (TauCeti.gaussianSecondMoment z ^ 2)) := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ uniformFinMeasure (Fin N → ℤˣ))
  have hclt := clt_unitSigns_tendstoInDistribution N
  let S : ℕ → (ℕ → Fin N → ℤˣ) → EuclideanSpace ℝ (Fin N) :=
    fun m ω ↦ (√(m : ℝ))⁻¹ • ∑ k ∈ Finset.range m, unitSignsToEuclidean (ω k)
  let f : EuclideanSpace ℝ (Fin N) → ℝ := fun v ↦ ‖∑ i : Fin N, v i • z i‖ ^ 2
  let B (m : ℕ) : ℝ := (∑ i : Fin N, (√(m : ℝ))⁻¹ * m * ‖z i‖) ^ 2
  have hf_cont : Continuous f := (Continuous.norm (continuous_finsetSum Finset.univ fun i _ ↦
    (EuclideanSpace.proj i).continuous.smul continuous_const)).pow 2
  have hY_eq (m : ℕ) (ω : ℕ → Fin N → ℤˣ) :
      f (S m ω) = ‖∑ i : Fin N, scaledRad m i ω • z i‖ ^ 2 := congrArg (‖·‖ ^ 2)
    (Finset.sum_congr rfl fun i _ ↦ by simp [S, scaledRad, unitSignsToEuclidean, Finset.sum_apply])
  have hbd_m (m : ℕ) (ω : ℕ → Fin N → ℤˣ) : f (S m ω) ≤ B m := by
    rw [hY_eq]; refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans <|
      Finset.sum_le_sum fun i _ ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (abs_scaledRad_le m i ω) (norm_nonneg _)) 2
  have hS_meas (m : ℕ) : Measurable (S m) := (measurable_const_smul (√(m : ℝ))⁻¹).comp
    (Finset.measurable_sum (Finset.range m) fun k _ ↦
      (Measurable.of_discrete (f := unitSignsToEuclidean)).comp (measurable_pi_apply k))
  have htrunc (R : ℝ) (hR : 0 < R) : Tendsto (fun m ↦ ∫ ω, min (f (S m ω)) R ∂P) atTop
      (𝓝 (∫ v, min (f v) R ∂stdGaussian (EuclideanSpace ℝ (Fin N)))) := by
    let b := BoundedContinuousFunction.mkOfBound
      ⟨fun v ↦ min (f v) R, hf_cont.min continuous_const⟩ R fun v₁ v₂ ↦ by
        change dist (min (f v₁) R) (min (f v₂) R) ≤ R; rw [Real.dist_eq, abs_sub_le_iff]
        constructor <;> linarith [min_le_right (f v₁) R, min_le_right (f v₂) R,
          le_min (sq_nonneg ‖∑ i, v₁ i • z i‖) hR.le, le_min (sq_nonneg ‖∑ i, v₂ i • z i‖) hR.le]
    simpa only [b, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk, id_eq] using
      (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
        hclt.forall_aemeasurable hclt.aemeasurable_limit).1 hclt b
  have ht := tendsto_integral_of_trunc_fourth (P := P)
    (γ := stdGaussian (EuclideanSpace ℝ (Fin N))) (Y := fun m ω ↦ f (S m ω)) (F := f)
    (fun _ _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _) (TauCeti.integrable_norm_sq_gaussianSum z)
    (fun m ↦ Integrable.of_bound (hf_cont.measurable.comp (hS_meas m)).aestronglyMeasurable (B m)
      (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbd_m m ω))
    (fun m ↦ Integrable.of_bound ((hf_cont.pow 2).measurable.comp
      (hS_meas m)).aestronglyMeasurable (B m ^ 2) (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (sq_nonneg _) (hbd_m m ω) 2))
    hf_cont.measurable (fun m ↦ hf_cont.measurable.comp (hS_meas m)) htrunc
    (fun m hm ↦ by simpa only [hY_eq] using clt_rademacher_fourth_moment_bound z hm)
  rw [TauCeti.gaussianSecondMoment_sq]
  exact ht.congr fun m ↦ integral_congr_ae (.of_forall fun ω ↦ hY_eq m ω)

private lemma tendsto_rademacherSecondMoment_finProd_sq {N : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (z : Fin N → Y) :
    Tendsto (fun m : ℕ ↦
        TauCeti.rademacherSecondMoment (fun p : Fin m × Fin N ↦ (√(m : ℝ))⁻¹ • z p.2) ^ 2)
      atTop (𝓝 (TauCeti.gaussianSecondMoment z ^ 2)) := by
  let _ : MeasurableSpace (Fin N → ℤˣ) := ⊤
  have : DiscreteMeasurableSpace (Fin N → ℤˣ) := ⟨fun _ ↦ trivial⟩
  have heq (m : ℕ) : ∫ ω : ℕ → Fin N → ℤˣ, ‖∑ i : Fin N, scaledRad m i ω • z i‖ ^ 2
        ∂Measure.infinitePi (fun _ : ℕ ↦ uniformFinMeasure (Fin N → ℤˣ)) =
      TauCeti.rademacherSecondMoment (fun p : Fin m × Fin N ↦ (√(m : ℝ))⁻¹ • z p.2) ^ 2 := by
    let _ : MeasurableSpace (Fin m × Fin N → ℤˣ) := ⊤
    have : DiscreteMeasurableSpace (Fin m × Fin N → ℤˣ) := ⟨fun _ ↦ trivial⟩
    simp_rw [show ∀ ω : ℕ → Fin N → ℤˣ, ∑ i : Fin N, scaledRad m i ω • z i =
        ∑ p : Fin m × Fin N, (ω p.1.1 p.2) • ((√(m : ℝ))⁻¹ • z p.2) from fun ω ↦ by
      rw [Fintype.sum_prod_type, Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [scaledRad, ← Fin.sum_univ_eq_sum_range _ m, Finset.mul_sum, Finset.sum_smul]
      exact Finset.sum_congr rfl fun k _ ↦ by
        simp [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, smul_smul, mul_comm]]
    rw [← integral_map (f := fun δ : Fin m × Fin N → ℤˣ ↦ ‖∑ p, δ p • ((√(m : ℝ))⁻¹ • z p.2)‖ ^ 2)
      (measurable_finProd_eval m N).aemeasurable Measurable.of_discrete.aestronglyMeasurable,
      infinitePi_map_finProd_eq_uniform, integral_uniformFinMeasure_real,
      TauCeti.rademacherSecondMoment_sq]
  simpa only [← heq] using tendsto_integral_inv_sqrt_rademacher_sq_eq_gaussianSecondMoment_sq z

private lemma gaussianSecondMoment_comp_equiv {ι κ Y : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : κ ≃ ι) (x : ι → Y) :
    TauCeti.gaussianSecondMoment (x ∘ e) = TauCeti.gaussianSecondMoment x :=
  le_antisymm (TauCeti.gaussianSecondMoment_le_of_weakTwo_le _ _ fun f ↦
    (e.sum_comp (fun i ↦ |f (x i)| ^ 2)).le) (TauCeti.gaussianSecondMoment_le_of_weakTwo_le _ _
      fun f ↦ (e.sum_comp (fun i ↦ |f (x i)| ^ 2)).symm.le)

private lemma gaussianSecondMoment_eq_zero_iff {ι Y : Type*} [Fintype ι]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (x : ι → Y) :
    TauCeti.gaussianSecondMoment x = 0 ↔ ∀ i : ι, x i = 0 := by
  refine ⟨fun hx0 i ↦ SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun f ↦ ?_,
    fun h0 ↦ by have : x = 0 := funext h0; simp [this]⟩
  let L : StrongDual ℝ (EuclideanSpace ℝ ι) :=
    (InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ ι)) (WithLp.toLp 2 (fun j ↦ f (x j)))
  have hvar : Var[L; stdGaussian (EuclideanSpace ℝ ι)] = ∑ j : ι, f (x j) ^ 2 := by
    rw [ProbabilityTheory.variance_dual_stdGaussian L, (InnerProductSpace.toDualMap ℝ
      (EuclideanSpace ℝ ι)).norm_map, PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
  have hle : Var[L; stdGaussian (EuclideanSpace ℝ ι)] ≤
      ‖f‖ ^ 2 * TauCeti.gaussianSecondMoment x ^ 2 := by
    rw [ProbabilityTheory.variance_eq_integral L.continuous.aemeasurable,
      ProbabilityTheory.integral_strongDual_stdGaussian L, TauCeti.gaussianSecondMoment_sq,
      ← integral_const_mul, show (fun ω ↦ (L ω - 0) ^ 2) = fun ω ↦ (L ω) ^ 2 from by ext; simp]
    refine integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
      ((TauCeti.integrable_norm_sq_gaussianSum x).const_mul _) (.of_forall fun g ↦ ?_)
    have hLg : L g = f (∑ j : ι, g j • x j) := by
      simp [L, InnerProductSpace.toDualMap_apply_apply,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, map_sum, f.map_smul, smul_eq_mul]
    dsimp only; rw [hLg, ← sq_abs (f _), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Real.norm_eq_abs _).symm.trans_le (f.le_opNorm _)) 2
  rw [hvar, hx0, zero_pow two_ne_zero, mul_zero] at hle
  exact sq_eq_zero_iff.1 (le_antisymm ((Finset.single_le_sum (fun j _ ↦
    sq_nonneg (f (x j))) (Finset.mem_univ i)).trans hle) (sq_nonneg _))

private lemma prod_sqrt_inv_norm_sq {𝕜 M : Type*} [RCLike 𝕜] [SeminormedAddCommGroup M]
    [NormedSpace 𝕜 M] {m N : ℕ} (hm : 1 ≤ m) (v : Fin N → M) :
    (∑ p : Fin m × Fin N, ‖(algebraMap ℝ 𝕜 (√(m : ℝ))⁻¹) • v p.2‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
      (∑ i : Fin N, ‖v i‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  rw [Fintype.sum_prod_type]; simp_rw [norm_smul, norm_algebraMap', Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg m)), Real.rpow_two, mul_pow, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow,
    Real.sq_sqrt hm_pos.le, ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]

private lemma real_le_toReal_mul {a b : ℝ} {C : ℝ≥0∞} (ha : 0 ≤ a) (hb : 0 ≤ b) (hC : C ≠ ∞)
    (h : ENNReal.ofReal a ≤ C * ENNReal.ofReal b) : a ≤ C.toReal * b := by
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) h
  rwa [ENNReal.toReal_ofReal ha, ENNReal.toReal_mul, ENNReal.toReal_ofReal hb] at h1

end CLTBridge

namespace ContinuousLinearMap

/-- **Gaussian type-2 bound with exact constant `1`**: for `[RCLike 𝕜]` and any finite family
`x : ι → E`, `gaussianSecondMoment (T ∘ x) ≤ T.rademacherTypeENorm 2 * ‖x‖_2`. -/
theorem gaussianSecondMoment_map_le_rademacherTypeENorm {𝕜 : Type u} [RCLike 𝕜]
    {E : Type v} {F : Type w} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]
    (T : E →L[𝕜] F) {ι : Type*} [Fintype ι] (x : ι → E) :
    ENNReal.ofReal (TauCeti.gaussianSecondMoment (fun i ↦ T (x i))) ≤
      T.rademacherTypeENorm 2 * ENNReal.ofReal ((∑ i : ι, ‖x i‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) := by
  let e := Fintype.equivFin ι; set N := Fintype.card ι; set x' := fun i ↦ x (e.symm i)
  rcases eq_or_ne (T.rademacherTypeENorm 2) ∞ with htop | hfin
  · rw [htop]; refine ofReal_le_top_mul_of (rpow_sum_nonneg _ 2 fun _ ↦ norm_nonneg _)
      fun h0 ↦ by simp [show (fun i ↦ T (x i)) = 0 from funext fun i ↦ norm_le_zero_iff.1 <|
        (T.le_opNorm (x i)).trans <| by
          rw [(rpow_sum_eq_zero_iff zero_lt_two fun _ ↦ norm_nonneg _).1 h0 i, mul_zero]]
  set C := (T.rademacherTypeENorm 2).toReal
  have hbd (m : ℕ) (hm : 1 ≤ m) : TauCeti.rademacherSecondMoment
      (fun p : Fin m × Fin N ↦ (√(m : ℝ))⁻¹ • T (x' p.2)) ^ 2 ≤
        C ^ 2 * ∑ i : Fin N, ‖x' i‖ ^ (2 : ℝ) := by
    have hle := real_le_toReal_mul (TauCeti.rademacherSecondMoment_nonneg _)
      (rpow_sum_nonneg _ 2 fun _ ↦ norm_nonneg _) hfin
      (T.rademacherSecondMoment_map_le_rademacherTypeENorm zero_lt_two
        (fun p : Fin m × Fin N ↦ (algebraMap ℝ 𝕜 (√(m : ℝ))⁻¹) • x' p.2))
    rw [prod_sqrt_inv_norm_sq hm x'] at hle
    simpa only [T.map_smul, algebraMap_smul, mul_pow, rpow_half_sq] using
      pow_le_pow_left₀ (TauCeti.rademacherSecondMoment_nonneg _) hle 2
  have hsq_le := le_of_tendsto (tendsto_rademacherSecondMoment_finProd_sq (fun i ↦ T (x' i)))
    (eventually_atTop.2 ⟨1, hbd⟩)
  rw [← gaussianSecondMoment_comp_equiv e.symm (fun i ↦ T (x i)),
    ← e.symm.sum_comp (fun i ↦ ‖x i‖ ^ (2 : ℝ)), ← ENNReal.ofReal_toReal hfin,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal <| (sq_le_sq₀ (TauCeti.gaussianSecondMoment_nonneg _)
    (mul_nonneg ENNReal.toReal_nonneg (rpow_sum_nonneg _ 2 fun _ ↦ norm_nonneg _))).1 <|
      by rwa [mul_pow, rpow_half_sq]

/-- **Gaussian cotype-2 bound with exact constant `1`**: for `[RCLike 𝕜]` and any finite family
`y : ι → F`, `(∑ i, ‖S (y i)‖^2)^(1/2) ≤ S.rademacherCotypeENorm 2 * gaussianSecondMoment y`. -/
theorem rpow_sum_norm_le_rademacherCotypeENorm_mul_gaussianSecondMoment {𝕜 : Type u} [RCLike 𝕜]
    {F : Type v} {G : Type w} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
    [IsScalarTower ℝ 𝕜 F] [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    (S : F →L[𝕜] G) {ι : Type*} [Fintype ι] (y : ι → F) :
    ENNReal.ofReal ((∑ i : ι, ‖S (y i)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ≤
      S.rademacherCotypeENorm 2 * ENNReal.ofReal (TauCeti.gaussianSecondMoment y) := by
  let e := Fintype.equivFin ι; set N := Fintype.card ι; set y' := fun i ↦ y (e.symm i)
  rcases eq_or_ne (S.rademacherCotypeENorm 2) ∞ with htop | hfin
  · rw [htop]; refine ofReal_le_top_mul_of (TauCeti.gaussianSecondMoment_nonneg y)
      fun hG0 ↦ (rpow_sum_eq_zero_iff zero_lt_two fun _ ↦ norm_nonneg _).2 fun i ↦ by
        simp [(gaussianSecondMoment_eq_zero_iff y).1 hG0 i]
  set K := (S.rademacherCotypeENorm 2).toReal
  have hbd (m : ℕ) (hm : 1 ≤ m) : ∑ i : Fin N, ‖S (y' i)‖ ^ (2 : ℝ) ≤ K ^ 2 *
      TauCeti.rademacherSecondMoment (fun p : Fin m × Fin N ↦ (√(m : ℝ))⁻¹ • y' p.2) ^ 2 := by
    have hle := real_le_toReal_mul (rpow_sum_nonneg _ 2 fun _ ↦ norm_nonneg _)
      (TauCeti.rademacherSecondMoment_nonneg _) hfin (S.rpow_sum_map_le_rademacherCotypeENorm
        zero_lt_two (fun p : Fin m × Fin N ↦ (algebraMap ℝ 𝕜 (√(m : ℝ))⁻¹) • y' p.2))
    simp_rw [S.map_smul] at hle; rw [prod_sqrt_inv_norm_sq hm (fun i ↦ S (y' i))] at hle
    simpa only [algebraMap_smul, rpow_half_sq, mul_pow] using
      pow_le_pow_left₀ (rpow_sum_nonneg _ 2 fun _ ↦ norm_nonneg _) hle 2
  have hsq_le := ge_of_tendsto (f := fun m : ℕ ↦ K ^ 2 * TauCeti.rademacherSecondMoment
      (fun p : Fin m × Fin N ↦ (√(m : ℝ))⁻¹ • y' p.2) ^ 2)
    (tendsto_const_nhds.mul (tendsto_rademacherSecondMoment_finProd_sq y'))
    (eventually_atTop.2 ⟨1, hbd⟩)
  rw [← gaussianSecondMoment_comp_equiv e.symm y,
    ← e.symm.sum_comp (fun i ↦ ‖S (y i)‖ ^ (2 : ℝ)), ← ENNReal.ofReal_toReal hfin,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal <| (sq_le_sq₀ (rpow_sum_nonneg _ 2 fun _ ↦ norm_nonneg _)
    (mul_nonneg ENNReal.toReal_nonneg (TauCeti.gaussianSecondMoment_nonneg _))).1 <|
      by rwa [rpow_half_sq, mul_pow]

private def realifyPair {𝕜 M : Type*} [RCLike 𝕜] [AddCommGroup M] [Module 𝕜 M] [Module ℝ M]
    {ι : Type*} (z : ι → M) (p : ι × Fin 2) : M :=
  if p.2 = 0 then (1 / √2 : ℝ) • z p.1 else (1 / √2 : ℝ) • ((RCLike.I : 𝕜) • z p.1)

private lemma realifyPair_map {𝕜 M N : Type*} [RCLike 𝕜] [NormedAddCommGroup M]
    [NormedSpace 𝕜 M] [NormedSpace ℝ M] [IsScalarTower ℝ 𝕜 M] [NormedAddCommGroup N]
    [NormedSpace 𝕜 N] [NormedSpace ℝ N] [IsScalarTower ℝ 𝕜 N] (L : M →L[𝕜] N) {ι : Type*}
    (z : ι → M) (p : ι × Fin 2) :
    L (realifyPair (𝕜 := 𝕜) z p) = realifyPair (𝕜 := 𝕜) (fun i ↦ L (z i)) p := by
  dsimp [realifyPair]; split_ifs <;> simp only [L.map_smul_of_tower]

private lemma sum_norm_sq_realifyPair {𝕜 M : Type*} [RCLike 𝕜] [SeminormedAddCommGroup M]
    [NormedSpace 𝕜 M] [NormedSpace ℝ M] (hI : (RCLike.I : 𝕜) ≠ 0) {ι : Type*} [Fintype ι]
    (z : ι → M) :
    ∑ p : ι × Fin 2, ‖realifyPair (𝕜 := 𝕜) z p‖ ^ (2 : ℝ) = ∑ i : ι, ‖z i‖ ^ (2 : ℝ) := by
  rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Fin.sum_univ_two]
  simp only [realifyPair, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, Real.rpow_two,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ 1 / √2 by positivity),
    RCLike.norm_I_of_ne_zero hI, one_mul, mul_pow, div_pow, one_pow, Real.sq_sqrt zero_le_two]
  ring

private lemma sum_abs_dual_realifyPair_sq {𝕜 E F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F] (T : E →L[𝕜] F) (fr : StrongDual ℝ F)
    {ι : Type*} [Fintype ι] (z : ι → E) :
    ∑ p : ι × Fin 2, |fr (realifyPair (𝕜 := 𝕜) (fun i ↦ T (z i)) p)| ^ 2 =
      (1 / 2 : ℝ) * ∑ i : ι, ‖(fr.extendRCLike.comp T) (z i)‖ ^ 2 := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_two]; simp only [realifyPair, ↓reduceIte, Fin.one_eq_zero_iff,
    OfNat.ofNat_ne_one, comp_apply, fr.map_smul, smul_eq_mul, abs_mul, mul_pow, sq_abs, div_pow,
    one_pow, Real.sq_sqrt zero_le_two, ← RCLike.normSq_eq_def', RCLike.normSq_apply,
    StrongDual.re_extendRCLike_apply, StrongDual.im_extendRCLike_apply]; ring

/-- **Kwapień–Maurey factorization theorem (`p = q = 2`, exact constant `1`)**:
for Banach target `G` over `ℝ` or `ℂ`,
`(S.comp T).factorableENorm 2 ≤ S.rademacherCotypeENorm 2 * T.rademacherTypeENorm 2`. -/
theorem factorableENorm_two_comp_le_cotype_mul_type {𝕜 : Type u} [RCLike 𝕜]
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G]
    (S : F →L[𝕜] G) (T : E →L[𝕜] F) :
    (S.comp T).factorableENorm 2 ≤ S.rademacherCotypeENorm 2 * T.rademacherTypeENorm 2 := by
  rcases eq_or_ne (S.rademacherCotypeENorm 2) ∞ with hS | hS
  · by_cases hT0 : T.rademacherTypeENorm 2 = 0
    · simp [(rademacherTypeENorm_eq_zero_iff zero_lt_two).1 hT0]
    · rw [hS, ENNReal.top_mul hT0]; exact le_top
  rcases eq_or_ne (T.rademacherTypeENorm 2) ∞ with hT | hT
  · by_cases hS0 : S.rademacherCotypeENorm 2 = 0
    · simp [(rademacherCotypeENorm_eq_zero_iff zero_lt_two).1 hS0]
    · rw [hT, ENNReal.mul_top hS0]; exact le_top
  let _ : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  let _ : NormedSpace ℝ F := .restrictScalars ℝ 𝕜 F
  let _ : NormedSpace ℝ G := .restrictScalars ℝ 𝕜 G
  have := IsScalarTower.restrictScalars ℝ 𝕜 E; have := IsScalarTower.restrictScalars ℝ 𝕜 F
  have := IsScalarTower.restrictScalars ℝ 𝕜 G
  set K := (S.rademacherCotypeENorm 2).toReal; set C := (T.rademacherTypeENorm 2).toReal
  have hK : 0 ≤ K := ENNReal.toReal_nonneg; have hC : 0 ≤ C := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_toReal hS, ← ENNReal.ofReal_toReal hT, ← ENNReal.ofReal_mul hK,
    factorableENorm_two_le_ofReal_iff_quadratic (S.comp T) (mul_nonneg hK hC)]
  intro n m x y hφ
  have hK_real {ι : Type} [Fintype ι] (w : ι → F) :
      (∑ j : ι, ‖S (w j)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ K * TauCeti.gaussianSecondMoment w :=
    real_le_toReal_mul (rpow_sum_nonneg _ 2 fun _ ↦ norm_nonneg _)
      (TauCeti.gaussianSecondMoment_nonneg w) hS
      (S.rpow_sum_norm_le_rademacherCotypeENorm_mul_gaussianSecondMoment w)
  have hC_real {ι : Type} [Fintype ι] (z : ι → E) : TauCeti.gaussianSecondMoment
      (fun i ↦ T (z i)) ≤ C * (∑ i : ι, ‖z i‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
    real_le_toReal_mul (TauCeti.gaussianSecondMoment_nonneg _)
      (rpow_sum_nonneg _ 2 fun _ ↦ norm_nonneg _) hT
      (T.gaussianSecondMoment_map_le_rademacherTypeENorm z)
  suffices hmain : (∑ j : Fin m, ‖S (T (y j))‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      (K * C) * (∑ i : Fin n, ‖x i‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) by
    have hsq := pow_le_pow_left₀ (rpow_sum_nonneg _ 2 fun _ ↦ norm_nonneg _) hmain 2
    rw [rpow_half_sq, mul_pow, rpow_half_sq] at hsq
    simpa only [Real.rpow_two, comp_apply] using hsq
  rcases eq_or_ne (RCLike.I : 𝕜) 0 with hI | hI
  · have hcomp : TauCeti.gaussianSecondMoment (fun j ↦ T (y j)) ≤
        TauCeti.gaussianSecondMoment (fun i ↦ T (x i)) := by
      refine TauCeti.gaussianSecondMoment_le_of_weakTwo_le _ _ fun fr ↦ ?_
      simp_rw [show ∀ z : E, |fr (T z)| ^ 2 = ‖(fr.extendRCLike.comp T) z‖ ^ 2 from fun z ↦ by
        rw [comp_apply, ← RCLike.normSq_eq_def', RCLike.normSq_apply,
          StrongDual.re_extendRCLike_apply, StrongDual.im_extendRCLike_apply, hI, zero_smul,
          map_zero, neg_zero, mul_zero, add_zero, sq_abs, sq]]
      exact hφ (fr.extendRCLike.comp T)
    exact (hK_real (fun j ↦ T (y j))).trans
      ((mul_le_mul_of_nonneg_left (hcomp.trans (hC_real x)) hK).trans_eq (mul_assoc _ _ _).symm)
  · have hcomp : TauCeti.gaussianSecondMoment (realifyPair (𝕜 := 𝕜) (fun j ↦ T (y j))) ≤
        TauCeti.gaussianSecondMoment (realifyPair (𝕜 := 𝕜) (fun i ↦ T (x i))) := by
      refine TauCeti.gaussianSecondMoment_le_of_weakTwo_le _ _ fun fr ↦ ?_
      rw [sum_abs_dual_realifyPair_sq T fr y, sum_abs_dual_realifyPair_sq T fr x]
      exact mul_le_mul_of_nonneg_left (hφ (fr.extendRCLike.comp T)) (by norm_num)
    rw [show ∑ j : Fin m, ‖S (T (y j))‖ ^ (2 : ℝ) =
        ∑ p : Fin m × Fin 2, ‖S (realifyPair (𝕜 := 𝕜) (fun j ↦ T (y j)) p)‖ ^ (2 : ℝ) from by
          simp_rw [realifyPair_map S]; exact (sum_norm_sq_realifyPair hI _).symm,
      ← sum_norm_sq_realifyPair hI x]
    have hC' := hC_real (realifyPair (𝕜 := 𝕜) x); simp_rw [realifyPair_map] at hC'
    exact (hK_real (realifyPair (𝕜 := 𝕜) (fun j ↦ T (y j)))).trans
      ((mul_le_mul_of_nonneg_left (hcomp.trans hC') hK).trans_eq (mul_assoc _ _ _).symm)

/-- **General Kwapień–Maurey factorization theorem (`1 ≤ q`)**: for `1 ≤ q` and Banach target
`G`, `(S.comp T).factorableENorm 2 ≤ S.rademacherCotypeENorm q * T.rademacherTypeENorm q`. -/
theorem factorableENorm_two_comp_le_cotype_mul_type_of_one_le {𝕜 : Type u} [RCLike 𝕜]
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G]
    {q : ℝ} (hq : 1 ≤ q) (S : F →L[𝕜] G) (T : E →L[𝕜] F) :
    (S.comp T).factorableENorm 2 ≤ S.rademacherCotypeENorm q * T.rademacherTypeENorm q := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  rcases lt_trichotomy q 2 with hlt | rfl | hgt
  · by_cases hS : S = 0; · simp [hS]
    by_cases hT : T = 0; · simp [hT]
    rw [rademacherCotypeENorm_eq_top_of_lt_two hq0 hlt hS,
      ENNReal.top_mul (by rwa [ne_eq, rademacherTypeENorm_eq_zero_iff hq0])]; exact le_top
  · exact factorableENorm_two_comp_le_cotype_mul_type S T
  · by_cases hS : S = 0; · simp [hS]
    by_cases hT : T = 0; · simp [hT]
    rw [rademacherTypeENorm_eq_top_of_two_lt hgt hT,
      ENNReal.mul_top (by rwa [ne_eq, rademacherCotypeENorm_eq_zero_iff hq0])]; exact le_top

/-- Kwapień–Maurey Hilbert factorization bound for the identity operator on a Banach space `E`. -/
theorem factorableENorm_two_id_le_cotype_mul_type {𝕜 : Type u} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] :
    (ContinuousLinearMap.id 𝕜 E).factorableENorm 2 ≤
      (ContinuousLinearMap.id 𝕜 E).rademacherCotypeENorm 2 *
        (ContinuousLinearMap.id 𝕜 E).rademacherTypeENorm 2 := by
  simpa using factorableENorm_two_comp_le_cotype_mul_type (.id 𝕜 E) (.id 𝕜 E)

end ContinuousLinearMap

end
