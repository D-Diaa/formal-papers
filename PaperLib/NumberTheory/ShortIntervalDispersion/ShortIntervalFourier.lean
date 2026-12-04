module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Periodic Fourier Truncation of Dilated Short-Interval Exponential Sums

Develops the $1$-periodic Fourier series expansion and quantitative $L^2([N, 2N])$ Parseval
truncation bound for the unclipped dilated short-interval exponential sum
$$\Phi(\alpha, \Delta, n; t)
  = \sum_{\lfloor t \rfloor_+ / n < m \le \lfloor t + \Delta \rfloor_+ / n} e(\alpha m n).$$

Writing $k_n = \mathrm{round}(\alpha n)$ and $\theta_n = \alpha n - k_n \in [-1/2, 1/2]$, for all
$t \ge 0$ and $n \ge 1$ the identity $\Phi(\alpha, \Delta, n; t) = e(\frac{\theta_n}{n} t)\,
G_{\theta_n, \Delta/n}(t / n)$ holds with the $1$-periodic wave
$G_{\theta, \eta}(s) = \sum_{\lfloor s \rfloor < m \le \lfloor s + \eta \rfloor} e(\theta (m - s))$.
Telescoping over unit shifts yields the exact Fourier coefficients
$\widehat{G_{\theta, \eta}}(r) = \int_0^\eta e((\theta + r) v)\,dv$, and Parseval's identity on
$\mathbb{R}/\mathbb{Z}$ controls the tail beyond $|r| \le R$.

## Main declarations

- `CircleMethod.norm_integral_stdExp_le`, `CircleMethod.norm_integral_stdExp_le_min`: oscillatory
  integral bounds $\left\|\int_0^\Delta e(\beta w)\,dw\right\| \le \min(\Delta, \delta^{-1})$ for
  $|\beta| \ge \delta > 0$.
- `CircleMethod.measurable_sum_Ioc_div_stdExp`: measurability of $t \mapsto \Phi(\alpha, \Delta,
  n; t)$.
- `CircleMethod.integral_norm_sum_Ioc_div_sub_fourier_sq_le`: quantitative $L^2([N, 2N])$ bound on
  the Fourier truncation error at cutoff $R \ge 1$.
-/

public section

namespace CircleMethod

open Complex Finset MeasureTheory Real

/-! ### 1. Oscillatory integral kernel bounds -/

/-- Trivial norm bound $\left\|\int_0^\Delta e(\beta w)\,dw\right\| \le \Delta$ for $\Delta \ge 0$.
-/
theorem norm_integral_stdExp_le {Δ : ℝ} (hΔ : 0 ≤ Δ) (β : ℝ) :
    ‖∫ w in (0 : ℝ)..Δ, stdExp (β * w)‖ ≤ Δ := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := Δ)
    (f := fun w : ℝ ↦ stdExp (β * w)) (C := 1) fun w _ ↦ (norm_stdExp _).le
  rwa [sub_zero, abs_of_nonneg hΔ, one_mul] at h

private lemma norm_integral_stdExp_le_inv_pi_mul {Δ β : ℝ} (hβ : β ≠ 0) :
    ‖∫ w in (0 : ℝ)..Δ, stdExp (β * w)‖ ≤ (Real.pi * |β|)⁻¹ := by
  have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
  have hpiC : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  let F : ℝ → ℂ := fun w ↦ (2 * (Real.pi : ℂ) * Complex.I * β)⁻¹ * stdExp (β * w)
  have hderiv : ∀ w ∈ Set.uIcc (0 : ℝ) Δ, HasDerivAt F (stdExp (β * w)) w := by
    intro w _
    have h1 : HasDerivAt (fun u : ℝ ↦ β * u) β w := by
      simpa using (hasDerivAt_id w).const_mul β
    have h2 : HasDerivAt (fun u : ℝ ↦ stdExp (β * u))
        (β • (2 * Real.pi * Complex.I * stdExp (β * w))) w :=
      HasDerivAt.scomp w (hasDerivAt_stdExp (β * w)) h1
    have h3 := h2.const_mul (2 * (Real.pi : ℂ) * Complex.I * β)⁻¹
    dsimp [F]
    convert h3 using 1
    rw [Complex.real_smul]
    field_simp [hpiC, hβC]
  have hint : IntervalIntegrable (fun w ↦ stdExp (β * w)) volume (0 : ℝ) Δ :=
    (by fun_prop : Continuous fun w : ℝ ↦ stdExp (β * w)).intervalIntegrable 0 Δ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hsub : F Δ - F 0 = (2 * (Real.pi : ℂ) * Complex.I * β)⁻¹ * (stdExp (β * Δ) - 1) := by
    simp [F, mul_sub]
  rw [hsub, norm_mul, norm_inv, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  have hnorm2 : ‖stdExp (β * Δ) - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [norm_stdExp, norm_one]; norm_num)
  calc (2 * Real.pi * |β|)⁻¹ * ‖stdExp (β * Δ) - 1‖
      ≤ (2 * Real.pi * |β|)⁻¹ * 2 := mul_le_mul_of_nonneg_left hnorm2 (by positivity)
    _ = (Real.pi * |β|)⁻¹ := by
        have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
        have habs_ne : |β| ≠ 0 := abs_ne_zero.mpr hβ
        field_simp [hpi_ne, habs_ne]

/-- Combined oscillatory kernel bound
$\left\|\int_0^\Delta e(\beta w)\,dw\right\| \le \min(\Delta, \delta^{-1})$ whenever $\Delta \ge 0$
and $0 < \delta \le |\beta|$. -/
theorem norm_integral_stdExp_le_min {Δ β δ : ℝ} (hΔ : 0 ≤ Δ) (hδ : 0 < δ) (hβ : δ ≤ |β|) :
    ‖∫ w in (0 : ℝ)..Δ, stdExp (β * w)‖ ≤ min Δ δ⁻¹ := by
  refine le_min (norm_integral_stdExp_le hΔ β) ?_
  have hβ_ne : β ≠ 0 := abs_pos.mp (hδ.trans_le hβ)
  have hpi1 : 1 ≤ Real.pi := by linarith [Real.two_le_pi]
  have hle : δ ≤ Real.pi * |β| := by nlinarith
  exact (norm_integral_stdExp_le_inv_pi_mul hβ_ne).trans (inv_anti₀ hδ hle)

/-! ### 2. Unit-periodic short-interval wave and exact Fourier coefficients -/

/-- Measurability of the unclipped dilated short-interval exponential sum
$t \mapsto \sum_{\lfloor t \rfloor_+ / n < m \le \lfloor t + \Delta \rfloor_+ / n} e(\alpha m n)$.
-/
theorem measurable_sum_Ioc_div_stdExp (α Δ : ℝ) (n : ℕ) :
    Measurable fun t : ℝ ↦
      ∑ m ∈ Finset.Ioc (⌊t⌋₊ / n) (⌊t + Δ⌋₊ / n), stdExp (α * ((m * n : ℕ) : ℝ)) :=
  (measurable_of_countable fun p : ℕ × ℕ ↦
    ∑ m ∈ Finset.Ioc (p.1 / n) (p.2 / n), stdExp (α * ((m * n : ℕ) : ℝ))).comp
    (Measurable.prodMk Nat.measurable_floor
      (Nat.measurable_floor.comp (measurable_id.add_const Δ)))

private lemma nat_floor_div_eq_int_floor {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (hn : 1 ≤ n) :
    ((⌊t⌋₊ / n : ℕ) : ℤ) = ⌊t / (n : ℝ)⌋ := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine (Int.floor_eq_iff.mpr ⟨?_, ?_⟩).symm
  · rw [Int.cast_natCast, le_div_iff₀ hnR]
    have h1 : ⌊t⌋₊ / n * n ≤ ⌊t⌋₊ := Nat.div_mul_le_self ⌊t⌋₊ n
    exact (show ((⌊t⌋₊ / n : ℕ) : ℝ) * n ≤ (⌊t⌋₊ : ℝ) by exact_mod_cast h1).trans (Nat.floor_le ht)
  · rw [Int.cast_natCast, div_lt_iff₀ hnR]
    by_contra! hge
    have h1 : (⌊t⌋₊ / n + 1) * n ≤ ⌊t⌋₊ :=
      (Nat.le_floor_iff ht).mpr (by exact_mod_cast hge)
    have h2 : ⌊t⌋₊ < (⌊t⌋₊ / n + 1) * n := by
      rw [add_mul, one_mul]; exact Nat.lt_div_mul_add hn
    omega

private noncomputable def perWave (θ η s : ℝ) : ℂ :=
  ∑ m ∈ Finset.Ioc ⌊s⌋ ⌊s + η⌋, stdExp (θ * ((m : ℝ) - s))

private lemma perWave_periodic (θ η : ℝ) : Function.Periodic (perWave θ η) 1 := by
  intro s
  dsimp [perWave]
  have h1 : ⌊s + 1⌋ = ⌊s⌋ + 1 := Int.floor_add_one s
  have h2 : ⌊s + 1 + η⌋ = ⌊s + η⌋ + 1 := by
    rw [show s + 1 + η = (s + η) + 1 by ring, Int.floor_add_one]
  rw [h1, h2]
  refine (Finset.sum_nbij (fun m ↦ m + 1) ?_ ?_ ?_ ?_).symm
  · intro m hm; rw [Finset.mem_Ioc] at hm ⊢; omega
  · intro _ _ _ _ h; dsimp at h; omega
  · intro m hm
    rw [Set.mem_image]
    rw [Finset.mem_coe, Finset.mem_Ioc] at hm
    exact ⟨m - 1, Finset.mem_coe.mpr (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩), by omega⟩
  · intro m _; push_cast; ring_nf

private lemma perWave_eq_sum_Icc (θ η : ℝ) (s : ℝ) :
    perWave θ η s = ∑ j ∈ Finset.Icc 1 (⌊η⌋₊ + 1),
      if (⌊s⌋ : ℝ) + (j : ℝ) ≤ s + η then stdExp (θ * ((⌊s⌋ : ℝ) + (j : ℝ) - s)) else 0 := by
  dsimp [perWave]
  rw [← Finset.sum_filter]
  refine (Finset.sum_nbij (fun j : ℕ ↦ ⌊s⌋ + (j : ℤ)) ?_ ?_ ?_ ?_).symm
  · intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hjI, hj_le⟩
    rw [Finset.mem_Icc] at hjI
    have hfl : ⌊s⌋ + (j : ℤ) ≤ ⌊s + η⌋ := Int.le_floor.mpr (by push_cast; exact hj_le)
    exact Finset.mem_Ioc.mpr ⟨by omega, hfl⟩
  · intro _ _ _ _ h; dsimp at h; omega
  · intro m hm
    rw [Set.mem_image]
    rw [Finset.mem_coe, Finset.mem_Ioc] at hm
    set j : ℕ := (m - ⌊s⌋).toNat
    have hj_eq : (j : ℤ) = m - ⌊s⌋ := Int.toNat_of_nonneg (by omega)
    have hm_eq : ⌊s⌋ + (j : ℤ) = m := by omega
    have hj1 : 1 ≤ j := by omega
    have hm_le : (m : ℝ) ≤ s + η := Int.floor_le (s + η) |>.trans' (by exact_mod_cast hm.2)
    have hs_lt : s - 1 < (⌊s⌋ : ℝ) := by linarith [Int.lt_floor_add_one s]
    have hη_lt : η < (⌊η⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one η
    have hjR_lt : (j : ℝ) < (⌊η⌋₊ : ℝ) + 2 := by
      have : (j : ℝ) = (m : ℝ) - (⌊s⌋ : ℝ) := by exact_mod_cast hj_eq
      linarith
    have hj_hi : j ≤ ⌊η⌋₊ + 1 := by
      have : (j : ℝ) < ((⌊η⌋₊ + 1 + 1 : ℕ) : ℝ) := by push_cast; linarith
      have : j < ⌊η⌋₊ + 1 + 1 := Nat.cast_lt.mp this
      omega
    refine ⟨j, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hj_hi⟩, ?_⟩),
      hm_eq⟩
    have : (⌊s⌋ : ℝ) + (j : ℝ) = (m : ℝ) := by exact_mod_cast hm_eq
    linarith
  · intro j _; push_cast; rfl

private lemma measurable_perWave (θ η : ℝ) :
    Measurable (perWave θ η) := by
  have heq : perWave θ η = fun s : ℝ ↦ ∑ j ∈ Finset.Icc 1 (⌊η⌋₊ + 1),
      if (⌊s⌋ : ℝ) + (j : ℝ) ≤ s + η then stdExp (θ * ((⌊s⌋ : ℝ) + (j : ℝ) - s)) else 0 :=
    funext (perWave_eq_sum_Icc θ η)
  rw [heq]
  refine Finset.measurable_sum _ fun j _ ↦ Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_le
      (((measurable_of_countable (Int.cast : ℤ → ℝ)).comp Int.measurable_floor).add_const (j : ℝ))
      (measurable_id.add_const η)
  · exact continuous_stdExp.measurable.comp (measurable_const.mul
      ((((measurable_of_countable (Int.cast : ℤ → ℝ)).comp Int.measurable_floor).add_const
        (j : ℝ)).sub measurable_id))

private lemma norm_perWave_le (θ η s : ℝ) :
    ‖perWave θ η s‖ ≤ (⌊η⌋₊ + 1 : ℝ) := by
  rw [perWave_eq_sum_Icc θ η s]
  calc ‖∑ j ∈ Finset.Icc 1 (⌊η⌋₊ + 1),
          if (⌊s⌋ : ℝ) + (j : ℝ) ≤ s + η then stdExp (θ * ((⌊s⌋ : ℝ) + (j : ℝ) - s)) else 0‖
      ≤ ∑ j ∈ Finset.Icc 1 (⌊η⌋₊ + 1), (1 : ℝ) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        split_ifs
        · exact (norm_stdExp _).le
        · simp
    _ = (⌊η⌋₊ + 1 : ℝ) := by simp

private lemma intervalIntegrable_perWave (θ η a b : ℝ) :
    IntervalIntegrable (perWave θ η) volume a b := by
  refine (intervalIntegrable_const (c := (⌊η⌋₊ + 1 : ℝ))).mono_fun'
    (measurable_perWave θ η).aestronglyMeasurable ?_
  filter_upwards with s
  exact norm_perWave_le θ η s

private lemma memLp_perWave (θ η : ℝ) :
    MemLp (perWave θ η) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  refine (memLp_top_of_bound (measurable_perWave θ η).aestronglyMeasurable (⌊η⌋₊ + 1 : ℝ)
    ?_).mono_exponent le_top
  filter_upwards with s
  exact norm_perWave_le θ η s

private lemma fourier_coe_one_eq_stdExp (r : ℤ) (s : ℝ) :
    fourier r (s : AddCircle (1 - (0 : ℝ))) = stdExp ((r : ℝ) * s) := by
  rw [fourier_coe_apply, stdExp_def]
  push_cast
  ring_nf

private lemma fourierCoeffOn_perWave (θ : ℝ) {η : ℝ} (hη : 0 < η) (r : ℤ) :
    fourierCoeffOn zero_lt_one (perWave θ η) r =
      ∫ v in (0 : ℝ)..η, stdExp ((θ + r) * v) := by
  set Q : ℕ := ⌊η⌋₊
  have hQ_le : (Q : ℝ) ≤ η := Nat.floor_le hη.le
  have hQ_gt : η < (Q : ℝ) + 1 := Nat.lt_floor_add_one η
  set c : ℝ := (Q : ℝ) + 1 - η
  have hc0 : 0 < c := by dsimp [c]; linarith
  have hc1 : c ≤ 1 := by dsimp [c]; linarith
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero, div_one, one_smul]
  have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc (0 : ℝ) 1 →
      fourier (-r) (s : AddCircle (1 - (0 : ℝ))) • perWave θ η s =
        (∑ j ∈ Finset.range Q, stdExp ((θ + r) * (((j + 1 : ℕ) : ℝ) - s))) +
          if c ≤ s then stdExp ((θ + r) * ((Q : ℝ) + 1 - s)) else 0 := by
    have hne1 : ∀ᵐ s : ℝ ∂volume, s ≠ 1 := by
      rw [ae_iff]; simp
    filter_upwards [hne1] with s hs1 hs
    rw [Set.uIoc_of_le zero_le_one, Set.mem_Ioc] at hs
    have hs_lt1 : s < 1 := lt_of_le_of_ne hs.2 hs1
    have hfl0 : ⌊s⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simp [hs.1.le], by simp [hs_lt1]⟩
    have hfour : fourier (-r) (s : AddCircle (1 - (0 : ℝ))) = stdExp (-(r : ℝ) * s) := by
      simpa using fourier_coe_one_eq_stdExp (-r) s
    rw [smul_eq_mul, hfour, perWave_eq_sum_Icc θ η s]
    simp only [hfl0, Int.cast_zero, zero_add]
    change (stdExp (-(r : ℝ) * s) * ∑ j ∈ Finset.Icc 1 (Q + 1),
        if (j : ℝ) ≤ s + η then stdExp (θ * ((j : ℝ) - s)) else 0) = _
    have hIcc_eq : Finset.Icc 1 (Q + 1) =
        insert (Q + 1) ((Finset.range Q).image (fun j ↦ j + 1)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hj
        rcases eq_or_lt_of_le hj.2 with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨j - 1, by omega, by omega⟩
      · rintro (rfl | ⟨k, hk, rfl⟩) <;> omega
    have hnotmem : Q + 1 ∉ (Finset.range Q).image (fun j ↦ j + 1) := by
      simp only [Finset.mem_image, Finset.mem_range]; rintro ⟨k, hk, h⟩; omega
    have hinj_add : Set.InjOn (fun j : ℕ ↦ j + 1) (Finset.range Q) :=
      fun _ _ _ _ h ↦ by dsimp at h; omega
    rw [hIcc_eq, Finset.sum_insert hnotmem, Finset.sum_image hinj_add, add_comm,
      mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hj_le : ((j + 1 : ℕ) : ℝ) ≤ s + η := by
        have : ((j + 1 : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hj
        linarith [hs.1]
      simp only [hj_le, ↓reduceIte, ← stdExp_add]
      have hphase : -(r : ℝ) * s + θ * (((j + 1 : ℕ) : ℝ) - s) =
          (θ + r) * (((j + 1 : ℕ) : ℝ) - s) - ((r * ((j + 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
        push_cast; ring
      rw [hphase, stdExp_sub_intCast]
    · simp only [show (((Q + 1 : ℕ) : ℝ) ≤ s + η) ↔ c ≤ s by
        dsimp [c]; push_cast; constructor <;> intro h <;> linarith]
      split_ifs with hcs
      · rw [← stdExp_add]
        have hphase : -(r : ℝ) * s + θ * (((Q + 1 : ℕ) : ℝ) - s) =
            (θ + r) * ((Q : ℝ) + 1 - s) - ((r * ((Q + 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
          push_cast; ring
        rw [hphase, stdExp_sub_intCast]
      · simp
  rw [intervalIntegral.integral_congr_ae hae]
  have hint_j : ∀ j ∈ Finset.range Q,
      IntervalIntegrable (fun s : ℝ ↦ stdExp ((θ + r) * (((j + 1 : ℕ) : ℝ) - s))) volume 0 1 :=
    fun j _ ↦ (by fun_prop : Continuous fun s : ℝ ↦
      stdExp ((θ + r) * (((j + 1 : ℕ) : ℝ) - s))).intervalIntegrable 0 1
  have hint_sum : IntervalIntegrable
      (fun s : ℝ ↦ ∑ j ∈ Finset.range Q, stdExp ((θ + r) * (((j + 1 : ℕ) : ℝ) - s))) volume 0 1 :=
    (show (fun s : ℝ ↦ ∑ j ∈ Finset.range Q, stdExp ((θ + r) * (((j + 1 : ℕ) : ℝ) - s))) =
      ∑ j ∈ Finset.range Q, fun s : ℝ ↦ stdExp ((θ + r) * (((j + 1 : ℕ) : ℝ) - s)) by
        ext s; simp) ▸ IntervalIntegrable.sum _ hint_j
  have hint_tail : ∀ a b : ℝ,
      IntervalIntegrable (fun s : ℝ ↦ if c ≤ s then stdExp ((θ + r) * ((Q : ℝ) + 1 - s)) else 0)
        volume a b := fun a b ↦ by
    have hmeas : Measurable fun s : ℝ ↦
        if c ≤ s then stdExp ((θ + r) * ((Q : ℝ) + 1 - s)) else 0 :=
      Measurable.ite (measurableSet_le measurable_const measurable_id)
        (by fun_prop : Continuous fun s : ℝ ↦
          stdExp ((θ + r) * ((Q : ℝ) + 1 - s))).measurable measurable_const
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hmeas.aestronglyMeasurable ?_
    filter_upwards with s
    split_ifs
    · exact (norm_stdExp _).le
    · simp
  rw [intervalIntegral.integral_add hint_sum (hint_tail 0 1),
    intervalIntegral.integral_finsetSum hint_j]
  have hpart1 : (∑ j ∈ Finset.range Q,
      ∫ s in (0 : ℝ)..1, stdExp ((θ + r) * (((j + 1 : ℕ) : ℝ) - s))) =
        ∫ v in (0 : ℝ)..(Q : ℝ), stdExp ((θ + r) * v) := by
    have heach : ∀ j ∈ Finset.range Q,
        (∫ s in (0 : ℝ)..1, stdExp ((θ + r) * (((j + 1 : ℕ) : ℝ) - s))) =
          ∫ v in (j : ℝ)..((j + 1 : ℕ) : ℝ), stdExp ((θ + r) * v) := fun j _ ↦ by
      have h := intervalIntegral.integral_comp_sub_left
        (fun v : ℝ ↦ stdExp ((θ + r) * v)) ((j + 1 : ℕ) : ℝ) (a := (0 : ℝ)) (b := 1)
      simpa [sub_zero] using h
    rw [Finset.sum_congr rfl heach]
    simpa using intervalIntegral.sum_integral_adjacent_intervals (a := fun j : ℕ ↦ (j : ℝ))
      (n := Q) fun k _ ↦ (by fun_prop : Continuous fun v : ℝ ↦
        stdExp ((θ + r) * v)).intervalIntegrable _ _
  have hpart2 : (∫ s in (0 : ℝ)..1,
      if c ≤ s then stdExp ((θ + r) * ((Q : ℝ) + 1 - s)) else 0) =
        ∫ v in (Q : ℝ)..η, stdExp ((θ + r) * v) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_tail 0 c) (hint_tail c 1)]
    have h0c : (∫ s in (0 : ℝ)..c,
        if c ≤ s then stdExp ((θ + r) * ((Q : ℝ) + 1 - s)) else 0) = 0 := by
      have haec : ∀ᵐ s ∂volume, s ∈ Set.uIoc (0 : ℝ) c →
          (if c ≤ s then stdExp ((θ + r) * ((Q : ℝ) + 1 - s)) else 0) = 0 := by
        have hnec : ∀ᵐ s : ℝ ∂volume, s ≠ c := by rw [ae_iff]; simp
        filter_upwards [hnec] with s hsc hs
        rw [Set.uIoc_of_le hc0.le, Set.mem_Ioc] at hs
        have hlt : ¬ (c ≤ s) := not_le.mpr (lt_of_le_of_ne hs.2 hsc)
        simp [hlt]
      rw [intervalIntegral.integral_congr_ae haec, intervalIntegral.integral_zero]
    have hc1_eq : (∫ s in c..1,
        if c ≤ s then stdExp ((θ + r) * ((Q : ℝ) + 1 - s)) else 0) =
          ∫ v in (Q : ℝ)..η, stdExp ((θ + r) * v) := by
      have hcongr : (∫ s in c..1,
          if c ≤ s then stdExp ((θ + r) * ((Q : ℝ) + 1 - s)) else 0) =
            ∫ s in c..1, stdExp ((θ + r) * ((Q : ℝ) + 1 - s)) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with s hs
        rw [Set.uIoc_of_le hc1, Set.mem_Ioc] at hs
        simp [hs.1.le]
      rw [hcongr]
      have h := intervalIntegral.integral_comp_sub_left
        (fun v : ℝ ↦ stdExp ((θ + r) * v)) ((Q : ℝ) + 1) (a := c) (b := 1)
      rw [h]
      have hhi : (Q : ℝ) + 1 - c = η := by dsimp [c]; ring
      have hlo : (Q : ℝ) + 1 - 1 = (Q : ℝ) := by ring
      rw [hlo, hhi]
    rw [h0c, zero_add, hc1_eq]
  rw [hpart1, hpart2]
  exact intervalIntegral.integral_add_adjacent_intervals
    ((by fun_prop : Continuous fun v : ℝ ↦ stdExp ((θ + r) * v)).intervalIntegrable 0 Q)
    ((by fun_prop : Continuous fun v : ℝ ↦ stdExp ((θ + r) * v)).intervalIntegrable Q η)

private lemma fourierCoeffOn_finset_sum {ι : Type*} (s : Finset ι) {a b : ℝ} (hab : a < b)
    (g : ι → ℝ → ℂ) (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume a b) (m : ℤ) :
    fourierCoeffOn hab (fun t ↦ ∑ i ∈ s, g i t) m =
      ∑ i ∈ s, fourierCoeffOn hab (g i) m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fourierCoeffOn_eq_integral]
  | insert i₀ s hi₀ ih =>
    have hg0 : IntervalIntegrable (g i₀) volume a b := hg i₀ (Finset.mem_insert_self i₀ s)
    have hgs : ∀ i ∈ s, IntervalIntegrable (g i) volume a b :=
      fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hgs_sum : IntervalIntegrable (fun t ↦ ∑ i ∈ s, g i t) volume a b :=
      (show (fun t ↦ ∑ i ∈ s, g i t) = ∑ i ∈ s, g i by ext t; simp) ▸
        IntervalIntegrable.sum s hgs
    have heq : (fun t ↦ ∑ i ∈ insert i₀ s, g i t) =
        fun t ↦ g i₀ t + ∑ i ∈ s, g i t := by
      ext t; exact Finset.sum_insert hi₀
    rw [heq, Finset.sum_insert hi₀, TauCeti.fourierCoeffOn_add hab hg0 hgs_sum, ih hgs]

private lemma sum_Ico_inv_sq_le {R M : ℕ} (hR : 1 ≤ R) :
    ∑ k ∈ Finset.Ico (R + 1) M, ((k : ℝ)⁻¹) ^ 2 ≤ (R : ℝ)⁻¹ := by
  by_cases hRM : R + 1 ≤ M
  · obtain ⟨K, rfl⟩ : ∃ K : ℕ, M = R + 1 + K := ⟨M - (R + 1), by omega⟩
    have hbij : (∑ k ∈ Finset.Ico (R + 1) (R + 1 + K), ((k : ℝ)⁻¹) ^ 2) ≤
        ∑ j ∈ Finset.range K, (((R + j : ℕ) : ℝ)⁻¹ - ((R + (j + 1) : ℕ) : ℝ)⁻¹) := by
      have hIco : Finset.Ico (R + 1) (R + 1 + K) =
          (Finset.range K).image (fun j ↦ R + 1 + j) := by
        ext k
        simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        constructor
        · intro hk; exact ⟨k - (R + 1), by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩; omega
      have hinj : Set.InjOn (fun j : ℕ ↦ R + 1 + j) (Finset.range K) :=
        fun _ _ _ _ h ↦ by dsimp at h; omega
      rw [hIco, Finset.sum_image hinj]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have ha : (0 : ℝ) < ((R + j : ℕ) : ℝ) := by positivity
      have hb : (0 : ℝ) < ((R + (j + 1) : ℕ) : ℝ) := by positivity
      have heq_b : ((R + 1 + j : ℕ) : ℝ) = ((R + (j + 1) : ℕ) : ℝ) := by push_cast; ring
      rw [heq_b]
      have hdiff : ((R + j : ℕ) : ℝ)⁻¹ - ((R + (j + 1) : ℕ) : ℝ)⁻¹ =
          (((R + j : ℕ) : ℝ) * ((R + (j + 1) : ℕ) : ℝ))⁻¹ := by
        have hsub1 : ((R + (j + 1) : ℕ) : ℝ) - ((R + j : ℕ) : ℝ) = 1 := by push_cast; ring
        field_simp [ha.ne', hb.ne']
        linarith
      rw [hdiff, sq, ← mul_inv]
      refine inv_anti₀ (mul_pos ha hb) ?_
      exact mul_le_mul_of_nonneg_right (by push_cast; linarith) hb.le
    have htel : (∑ j ∈ Finset.range K, (((R + j : ℕ) : ℝ)⁻¹ - ((R + (j + 1) : ℕ) : ℝ)⁻¹)) =
        (R : ℝ)⁻¹ - ((R + K : ℕ) : ℝ)⁻¹ := by
      have h := Finset.sum_range_sub' (fun j : ℕ ↦ ((R + j : ℕ) : ℝ)⁻¹) K
      simpa using h
    rw [htel] at hbij
    linarith [show (0 : ℝ) ≤ ((R + K : ℕ) : ℝ)⁻¹ by positivity]
  · rw [Finset.Ico_eq_empty_of_le (not_le.mp hRM).le, Finset.sum_empty]
    positivity

private lemma integral_zero_one_perWave_tail_sq_le {θ η : ℝ} (hθ : |θ| ≤ 1 / 2) (hη : 0 < η)
    {R : ℕ} (hR : 1 ≤ R) :
    (∫ s in (0 : ℝ)..1,
      ‖perWave θ η s - ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
        fourierCoeffOn zero_lt_one (perWave θ η) r *
          fourier r (s : AddCircle (1 - (0 : ℝ)))‖ ^ 2) ≤ 2 / (R : ℝ) := by
  let P_R : ℝ → ℂ := fun s ↦ ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
    fourierCoeffOn zero_lt_one (perWave θ η) r * fourier r (s : AddCircle (1 - (0 : ℝ)))
  let T_R : ℝ → ℂ := fun s ↦ perWave θ η s - P_R s
  have hcont_PR : Continuous P_R := by
    rw [show P_R = fun s : ℝ ↦ ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
      fourierCoeffOn zero_lt_one (perWave θ η) r * fourier r (s : AddCircle (1 - (0 : ℝ))) from rfl]
    fun_prop
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hmem_PR : MemLp P_R 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    set C_PR : ℝ := ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
      ‖fourierCoeffOn zero_lt_one (perWave θ η) r‖
    refine (memLp_top_of_bound hcont_PR.measurable.aestronglyMeasurable C_PR ?_).mono_exponent
      le_top
    filter_upwards with s
    simp only [P_R]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    rw [norm_mul, fourier_coe_one_eq_stdExp, norm_stdExp, mul_one]
  have hmem_TR : MemLp T_R 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    (memLp_perWave θ η).sub hmem_PR
  have hcoeff_TR : ∀ m : ℤ, fourierCoeffOn zero_lt_one T_R m =
      if m ∈ Finset.Icc (-(R : ℤ)) (R : ℤ) then 0
      else fourierCoeffOn zero_lt_one (perWave θ η) m := by
    intro m
    have hint_each : ∀ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
        IntervalIntegrable (fun s : ℝ ↦ fourierCoeffOn zero_lt_one (perWave θ η) r *
          fourier r (s : AddCircle (1 - (0 : ℝ)))) volume 0 1 :=
      fun r _ ↦ (continuous_const.mul ((fourier r).continuous.comp
        (AddCircle.continuous_mk' _))).intervalIntegrable 0 1
    rw [show T_R = fun s ↦ perWave θ η s - P_R s from rfl,
      TauCeti.fourierCoeffOn_sub zero_lt_one (intervalIntegrable_perWave θ η 0 1)
        (hcont_PR.intervalIntegrable 0 1)]
    change fourierCoeffOn zero_lt_one (perWave θ η) m -
        fourierCoeffOn zero_lt_one
          (fun s ↦ ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
            fourierCoeffOn zero_lt_one (perWave θ η) r *
              fourier r (s : AddCircle (1 - (0 : ℝ)))) m = _
    rw [fourierCoeffOn_finset_sum _ zero_lt_one _ hint_each m]
    have hsingle : ∀ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
        fourierCoeffOn zero_lt_one (fun s : ℝ ↦ fourierCoeffOn zero_lt_one (perWave θ η) r *
          fourier r (s : AddCircle (1 - (0 : ℝ)))) m =
          if r = m then fourierCoeffOn zero_lt_one (perWave θ η) m else 0 := by
      intro r _
      rw [fourierCoeffOn.const_mul, TauCeti.fourierCoeffOn_fourier zero_lt_one r m,
        Pi.single_apply]
      by_cases hrm : r = m
      · subst hrm; simp
      · have hmr : m ≠ r := Ne.symm hrm
        simp [hrm, hmr]
    rw [Finset.sum_congr rfl hsingle]
    by_cases hm : m ∈ Finset.Icc (-(R : ℤ)) (R : ℤ)
    · simp [hm]
    · simp [hm]
  have hhasSum := hasSum_sq_fourierCoeffOn zero_lt_one hmem_TR
  simp only [sub_zero, inv_one, one_smul] at hhasSum
  refine hasSum_le_of_sum_le hhasSum fun F ↦ ?_
  set M : ℕ := R + 1 + F.sup Int.natAbs + 1
  let F_pos : Finset ℤ := (Finset.Ico (R + 1) M).image (fun k : ℕ ↦ (k : ℤ))
  let F_neg : Finset ℤ := (Finset.Ico (R + 1) M).image (fun k : ℕ ↦ -(k : ℤ))
  have hinj_pos : Set.InjOn (fun k : ℕ ↦ (k : ℤ)) (Finset.Ico (R + 1) M) :=
    fun _ _ _ _ h ↦ Int.ofNat.inj h
  have hinj_neg : Set.InjOn (fun k : ℕ ↦ -(k : ℤ)) (Finset.Ico (R + 1) M) :=
    fun _ _ _ _ h ↦ by dsimp at h; omega
  have hterm_bd : ∀ m : ℤ, m ∉ Finset.Icc (-(R : ℤ)) (R : ℤ) →
      ‖fourierCoeffOn zero_lt_one (perWave θ η) m‖ ^ 2 ≤ ((m.natAbs : ℝ)⁻¹) ^ 2 := by
    intro m hm
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm
    have hm_abs : R + 1 ≤ m.natAbs := by omega
    have hm_pos : (0 : ℝ) < (m.natAbs : ℝ) := Nat.cast_pos.mpr (by omega)
    have hθm : (m.natAbs : ℝ) / 2 ≤ |θ + (m : ℝ)| := by
      have hmR : |(m : ℝ)| = (m.natAbs : ℝ) := by
        rcases Int.natAbs_eq m with heq | heq
        · conv_lhs => rw [heq, Int.cast_natCast]
          exact abs_of_nonneg (Nat.cast_nonneg _)
        · conv_lhs => rw [heq, Int.cast_neg, Int.cast_natCast]
          rw [abs_neg]
          exact abs_of_nonneg (Nat.cast_nonneg _)
      have htri : |(m : ℝ)| - |θ| ≤ |θ + (m : ℝ)| := by
        have := abs_sub_abs_le_abs_sub (m : ℝ) (-θ)
        simpa [sub_neg_eq_add, add_comm] using this
      have h1 : (1 : ℝ) ≤ (m.natAbs : ℝ) := by exact_mod_cast (show 1 ≤ m.natAbs by omega)
      linarith
    have hβ_ne : θ + (m : ℝ) ≠ 0 := abs_pos.mp (by linarith)
    rw [fourierCoeffOn_perWave θ hη m]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    refine (norm_integral_stdExp_le_inv_pi_mul hβ_ne).trans ?_
    refine inv_anti₀ hm_pos ?_
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    nlinarith
  have hsub_union : F.filter (fun m ↦ m ∉ Finset.Icc (-(R : ℤ)) (R : ℤ)) ⊆ F_pos ∪ F_neg := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmF, hm_out⟩
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm_out
    have hsup : m.natAbs ≤ F.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hmF
    have hltM : m.natAbs < M := by dsimp [M]; omega
    have hgeR : R + 1 ≤ m.natAbs := by omega
    rw [Finset.mem_union]
    rcases le_or_gt 0 m with hm0 | hm0
    · left
      rw [Finset.mem_image]
      exact ⟨m.natAbs, Finset.mem_Ico.mpr ⟨hgeR, hltM⟩, Int.natAbs_of_nonneg hm0⟩
    · right
      rw [Finset.mem_image]
      exact ⟨m.natAbs, Finset.mem_Ico.mpr ⟨hgeR, hltM⟩, by omega⟩
  calc ∑ m ∈ F, ‖fourierCoeffOn zero_lt_one T_R m‖ ^ 2
      = ∑ m ∈ F, if m ∈ Finset.Icc (-(R : ℤ)) (R : ℤ) then 0
          else ‖fourierCoeffOn zero_lt_one (perWave θ η) m‖ ^ 2 := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [hcoeff_TR m]; split_ifs <;> simp
    _ = ∑ m ∈ F.filter (fun m ↦ m ∉ Finset.Icc (-(R : ℤ)) (R : ℤ)),
          ‖fourierCoeffOn zero_lt_one (perWave θ η) m‖ ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        by_cases hm : m ∈ Finset.Icc (-(R : ℤ)) (R : ℤ) <;> simp [hm]
    _ ≤ ∑ m ∈ F.filter (fun m ↦ m ∉ Finset.Icc (-(R : ℤ)) (R : ℤ)),
          ((m.natAbs : ℝ)⁻¹) ^ 2 :=
        Finset.sum_le_sum fun m hm ↦ hterm_bd m (Finset.mem_filter.mp hm).2
    _ ≤ ∑ m ∈ F_pos ∪ F_neg, ((m.natAbs : ℝ)⁻¹) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_union fun _ _ _ ↦ sq_nonneg _
    _ ≤ (∑ m ∈ F_pos, ((m.natAbs : ℝ)⁻¹) ^ 2) +
          (∑ m ∈ F_neg, ((m.natAbs : ℝ)⁻¹) ^ 2) := by
        have hunion := Finset.sum_union_inter (s₁ := F_pos) (s₂ := F_neg)
          (f := fun m : ℤ ↦ ((m.natAbs : ℝ)⁻¹) ^ 2)
        have hinter : 0 ≤ ∑ m ∈ F_pos ∩ F_neg, ((m.natAbs : ℝ)⁻¹) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        linarith
    _ = 2 * ∑ k ∈ Finset.Ico (R + 1) M, ((k : ℝ)⁻¹) ^ 2 := by
        dsimp [F_pos, F_neg]
        rw [Finset.sum_image hinj_pos, Finset.sum_image hinj_neg]
        simp only [Int.natAbs_natCast, Int.natAbs_neg]
        ring
    _ ≤ 2 / (R : ℝ) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (sum_Ico_inv_sq_le hR) zero_le_two

/-- **Quantitative $L^2([N, 2N])$ periodic Fourier truncation bound** for the unclipped dilated
short-interval exponential sum ($n \ge 1$, $R \ge 1$, $\Delta > 0$, $N \ge 0$):
$$\int_N^{2N} \left\|\Phi(\alpha, \Delta, n; t) - e(\alpha t) \sum_{r = -R}^{R}
  \frac{1}{n}\,\mathcal{K}\!\left(\frac{\mathrm{round}(\alpha n) - r}{n}\right)
  e\!\left(-\frac{\mathrm{round}(\alpha n) - r}{n}\,t\right)\right\|^2 dt
  \le \frac{2(N + 2n)}{R}.$$ -/
theorem integral_norm_sum_Ioc_div_sub_fourier_sq_le (α : ℝ) {Δ N : ℝ} (hΔ : 0 < Δ)
    (hN : 0 ≤ N) {n R : ℕ} (hn : 1 ≤ n) (hR : 1 ≤ R) :
    (∫ t in N..(2 * N),
      ‖(∑ m ∈ Finset.Ioc (⌊t⌋₊ / n) (⌊t + Δ⌋₊ / n), stdExp (α * ((m * n : ℕ) : ℝ))) -
        stdExp (α * t) * ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
          ((n : ℂ)⁻¹ * ∫ w in (0 : ℝ)..Δ,
            stdExp ((α - ((round (α * n) - r : ℤ) : ℝ) / n) * w)) *
          stdExp (-(((round (α * n) - r : ℤ) : ℝ) / n) * t)‖ ^ 2) ≤
      2 * (N + 2 * (n : ℝ)) / (R : ℝ) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn0 : (n : ℝ) ≠ 0 := hnR.ne'
  set k_n : ℤ := round (α * (n : ℝ))
  set θ : ℝ := α * (n : ℝ) - (k_n : ℝ)
  set η : ℝ := Δ / (n : ℝ)
  have hη : 0 < η := div_pos hΔ hnR
  have hθ : |θ| ≤ 1 / 2 := abs_sub_round (α * (n : ℝ))
  let T_R : ℝ → ℂ := fun s ↦ perWave θ η s - ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
    fourierCoeffOn zero_lt_one (perWave θ η) r * fourier r (s : AddCircle (1 - (0 : ℝ)))
  have hper_TR : Function.Periodic (fun s : ℝ ↦ ‖T_R s‖ ^ 2) 1 := by
    intro s
    have hTR : T_R (s + 1) = T_R s := by
      change perWave θ η (s + 1) -
          (∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
            fourierCoeffOn zero_lt_one (perWave θ η) r *
              fourier r ((s + 1 : ℝ) : AddCircle (1 - (0 : ℝ)))) =
        perWave θ η s -
          (∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
            fourierCoeffOn zero_lt_one (perWave θ η) r *
              fourier r (s : AddCircle (1 - (0 : ℝ))))
      rw [perWave_periodic θ η s]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [fourier_coe_one_eq_stdExp, fourier_coe_one_eq_stdExp,
        show (r : ℝ) * (s + 1) = (r : ℝ) * s + (r : ℝ) by ring, stdExp_add_intCast]
    simp only [hTR]
  have hint_TR_sq : ∀ a b : ℝ, IntervalIntegrable (fun s : ℝ ↦ ‖T_R s‖ ^ 2) volume a b := by
    intro a b
    have hmeas_TR : Measurable T_R := (measurable_perWave θ η).sub
      (Finset.measurable_sum _ fun r _ ↦ measurable_const.mul
        (((fourier r).continuous.comp (AddCircle.continuous_mk' _)).measurable))
    set B_TR : ℝ := (⌊η⌋₊ + 1 : ℝ) + ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
      ‖fourierCoeffOn zero_lt_one (perWave θ η) r‖
    refine (intervalIntegrable_const (c := B_TR ^ 2)).mono_fun'
      (hmeas_TR.norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with s
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
    refine add_le_add (norm_perWave_le θ η s) ?_
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    rw [norm_mul, fourier_coe_one_eq_stdExp, norm_stdExp, mul_one]
  have hcoeff_scale : ∀ r : ℤ,
      fourierCoeffOn zero_lt_one (perWave θ η) r =
        (n : ℂ)⁻¹ * ∫ w in (0 : ℝ)..Δ, stdExp ((α - ((k_n - r : ℤ) : ℝ) / n) * w) := by
    intro r
    rw [fourierCoeffOn_perWave θ hη r]
    have hcomp := (intervalIntegral.inv_smul_integral_comp_div
      (fun v : ℝ ↦ stdExp ((θ + (r : ℝ)) * v)) (n : ℝ) (a := (0 : ℝ)) (b := Δ)).symm
    rw [zero_div, show Δ / (n : ℝ) = η from rfl, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_natCast] at hcomp
    rw [hcomp]
    congr 1
    refine intervalIntegral.integral_congr fun w _ ↦ ?_
    congr 1
    dsimp [θ]
    push_cast
    field_simp [hn0]
    ring
  have hpt_eq : ∀ t ∈ Set.uIcc N (2 * N),
      ‖(∑ m ∈ Finset.Ioc (⌊t⌋₊ / n) (⌊t + Δ⌋₊ / n), stdExp (α * ((m * n : ℕ) : ℝ))) -
        stdExp (α * t) * ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
          ((n : ℂ)⁻¹ * ∫ w in (0 : ℝ)..Δ,
            stdExp ((α - ((k_n - r : ℤ) : ℝ) / n) * w)) *
          stdExp (-(((k_n - r : ℤ) : ℝ) / n) * t)‖ ^ 2 =
        ‖T_R (t / (n : ℝ))‖ ^ 2 := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith : N ≤ 2 * N)] at ht
    have ht0 : 0 ≤ t := hN.trans ht.1
    have htΔ0 : 0 ≤ t + Δ := by linarith
    have hsum_eq : (∑ m ∈ Finset.Ioc (⌊t⌋₊ / n) (⌊t + Δ⌋₊ / n), stdExp (α * ((m * n : ℕ) : ℝ))) =
        stdExp ((θ / (n : ℝ)) * t) * perWave θ η (t / (n : ℝ)) := by
      dsimp [perWave]
      have hfl1 : ⌊t / (n : ℝ)⌋ = ((⌊t⌋₊ / n : ℕ) : ℤ) :=
        (nat_floor_div_eq_int_floor ht0 hn).symm
      have hfl2 : ⌊t / (n : ℝ) + η⌋ = ((⌊t + Δ⌋₊ / n : ℕ) : ℤ) := by
        rw [show t / (n : ℝ) + η = (t + Δ) / (n : ℝ) by dsimp [η]; ring]
        exact (nat_floor_div_eq_int_floor htΔ0 hn).symm
      rw [hfl1, hfl2, Finset.mul_sum]
      refine Finset.sum_nbij (Nat.cast : ℕ → ℤ) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Ioc] at hm ⊢; omega
      · exact fun _ _ _ _ h ↦ Int.ofNat.inj h
      · intro z hz
        rw [Set.mem_image]
        rw [Finset.mem_coe, Finset.mem_Ioc] at hz
        have hpos_z : 0 < z := lt_of_le_of_lt (Int.natCast_nonneg _) hz.1
        have hz_eq : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hpos_z.le
        have hlo_z : ⌊t⌋₊ / n < z.toNat := Int.ofNat_lt.mp (hz_eq.symm ▸ hz.1)
        have hhi_z : z.toNat ≤ ⌊t + Δ⌋₊ / n := Int.ofNat_le.mp (hz_eq.symm ▸ hz.2)
        exact ⟨z.toNat, Finset.mem_coe.mpr (Finset.mem_Ioc.mpr ⟨hlo_z, hhi_z⟩), hz_eq⟩
      · intro m _
        rw [← stdExp_add]
        have hphase : α * ((m * n : ℕ) : ℝ) =
            ((θ / (n : ℝ)) * t + θ * (((m : ℤ) : ℝ) - t / (n : ℝ))) +
              ((k_n * (m : ℤ) : ℤ) : ℝ) := by
          dsimp [θ]; push_cast; field_simp [hn0]; ring
        rw [hphase, stdExp_add_intCast]
    have hfour_eq : stdExp (α * t) * ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
          ((n : ℂ)⁻¹ * ∫ w in (0 : ℝ)..Δ,
            stdExp ((α - ((k_n - r : ℤ) : ℝ) / n) * w)) *
          stdExp (-(((k_n - r : ℤ) : ℝ) / n) * t) =
        stdExp ((θ / (n : ℝ)) * t) * ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
          fourierCoeffOn zero_lt_one (perWave θ η) r *
            fourier r ((t / (n : ℝ) : ℝ) : AddCircle (1 - (0 : ℝ))) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hcoeff_scale r, fourier_coe_one_eq_stdExp]
      have hexp : stdExp (α * t) * stdExp (-(((k_n - r : ℤ) : ℝ) / n) * t) =
          stdExp ((θ / (n : ℝ)) * t) * stdExp ((r : ℝ) * (t / (n : ℝ))) := by
        rw [← stdExp_add, ← stdExp_add]
        congr 1
        dsimp [θ]; push_cast; field_simp [hn0]; ring
      calc stdExp (α * t) * (((n : ℂ)⁻¹ * ∫ w in (0 : ℝ)..Δ,
              stdExp ((α - ((k_n - r : ℤ) : ℝ) / n) * w)) *
              stdExp (-(((k_n - r : ℤ) : ℝ) / n) * t))
          = ((n : ℂ)⁻¹ * ∫ w in (0 : ℝ)..Δ,
              stdExp ((α - ((k_n - r : ℤ) : ℝ) / n) * w)) *
              (stdExp (α * t) * stdExp (-(((k_n - r : ℤ) : ℝ) / n) * t)) := by ring
        _ = ((n : ℂ)⁻¹ * ∫ w in (0 : ℝ)..Δ,
              stdExp ((α - ((k_n - r : ℤ) : ℝ) / n) * w)) *
              (stdExp ((θ / (n : ℝ)) * t) * stdExp ((r : ℝ) * (t / (n : ℝ)))) := by rw [hexp]
        _ = stdExp ((θ / (n : ℝ)) * t) * (((n : ℂ)⁻¹ * ∫ w in (0 : ℝ)..Δ,
              stdExp ((α - ((k_n - r : ℤ) : ℝ) / n) * w)) *
              stdExp ((r : ℝ) * (t / (n : ℝ)))) := by ring
    rw [hsum_eq, hfour_eq, ← mul_sub, norm_mul, norm_stdExp, one_mul]
  rw [intervalIntegral.integral_congr hpt_eq,
    intervalIntegral.integral_comp_div (fun s : ℝ ↦ ‖T_R s‖ ^ 2) hn0, smul_eq_mul]
  set a0 : ℝ := N / (n : ℝ)
  set K : ℕ := ⌊N / (n : ℝ)⌋₊ + 1
  have hb_le : 2 * N / (n : ℝ) ≤ a0 + (K : ℝ) := by
    have hlt : N / (n : ℝ) < (K : ℝ) := by dsimp [K]; push_cast; exact Nat.lt_floor_add_one _
    have h2 : 2 * N / (n : ℝ) = a0 + N / (n : ℝ) := by dsimp [a0]; ring
    linarith
  have hab_le : a0 ≤ 2 * N / (n : ℝ) := by
    dsimp [a0]; exact div_le_div_of_nonneg_right (by linarith) hnR.le
  have hmono_int : (∫ s in a0..(2 * N / (n : ℝ)), ‖T_R s‖ ^ 2) ≤
      ∫ s in a0..(a0 + (K : ℝ)), ‖T_R s‖ ^ 2 :=
    intervalIntegral.integral_mono_interval le_rfl hab_le hb_le
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) (hint_TR_sq a0 (a0 + K))
  have hper_int : (∫ s in a0..(a0 + (K : ℝ)), ‖T_R s‖ ^ 2) =
      (K : ℝ) * ∫ s in (0 : ℝ)..1, ‖T_R s‖ ^ 2 := by
    have hz := hper_TR.intervalIntegral_add_zsmul_eq (K : ℤ) a0 hint_TR_sq
    have h0 := hper_TR.intervalIntegral_add_eq a0 0
    simp only [zsmul_eq_mul, Int.cast_natCast, mul_one, zero_add] at hz h0
    rw [hz, h0]
  have hK_mul : (n : ℝ) * (K : ℝ) ≤ N + 2 * (n : ℝ) := by
    have hfl : (⌊N / (n : ℝ)⌋₊ : ℝ) ≤ N / (n : ℝ) := Nat.floor_le (by positivity)
    have hK_le : (K : ℝ) ≤ N / (n : ℝ) + 1 := by dsimp [K]; push_cast; linarith
    calc (n : ℝ) * (K : ℝ)
        ≤ (n : ℝ) * (N / (n : ℝ) + 1) := mul_le_mul_of_nonneg_left hK_le hnR.le
      _ = N + (n : ℝ) := by field_simp [hn0]
      _ ≤ N + 2 * (n : ℝ) := by linarith
  calc (n : ℝ) * ∫ s in a0..(2 * N / (n : ℝ)), ‖T_R s‖ ^ 2
      ≤ (n : ℝ) * ((K : ℝ) * ∫ s in (0 : ℝ)..1, ‖T_R s‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hmono_int.trans_eq hper_int) hnR.le
    _ = ((n : ℝ) * (K : ℝ)) * ∫ s in (0 : ℝ)..1, ‖T_R s‖ ^ 2 := by ring
    _ ≤ (N + 2 * (n : ℝ)) * (2 / (R : ℝ)) :=
        mul_le_mul hK_mul (integral_zero_one_perWave_tail_sq_le hθ hη hR)
          (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _) (by positivity)
    _ = 2 * (N + 2 * (n : ℝ)) / (R : ℝ) := by ring

end CircleMethod
